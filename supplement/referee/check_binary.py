"""Independent recomputation for Astra's 10.2 binary-split ranges (564c1da,
reviews/2026-12-13/erdos1189/Ozturk/binary.py).  Referee code; imports
nothing from Astra.

Binary split of e (2-part A < e) in an irreducible D with covering residue
a (integer representative): rows a+b*e mod 2A and a+(1-b)*e mod 2e, b in {0,1}.
Distinct output required.  r = least covering subset size of the output under
reassignment; s = least covering subset size with the displayed residues.

Part 1 (exhaustive, k=5..10).  Catalog of MIN sets: all k-sets with
F(lcm)<=k-1 and the top-power condition, decided by min_fast (check_spectrum.py).  For k<=10
MIN = IRR (verified earlier in check_104*.py).  r = least size of a catalog
set inside the output (a smallest covering subset is itself MIN).  All
covering assignments of D are enumerated up to global translation (row
order by modulus, residue of row i pinned to [0, gcd(lcm of earlier, d_i)));
both b are tried, which also absorbs the choice of representative of a mod e.
s is an exact minimum set cover (iterative deepening on the least uncovered
point).  Compared against Astra's lists.

Part 2.  Every witness printed in binary.log is re-verified directly: the
output covers, s by exact set cover, r by coverable_fast on all subsets of
size r-1 (none) and r (some) -- no catalog used.

Part 3.  The infinite families in binary.py's slice r=5, e even: (5,5) and
(5,k) from the digit construction for k=8..16, (5,k-2) from the 5-row
construction for k=12..16.  Input MIN by pointwise scan with k = 1+F(N)
(so IRR by the equality lemma), output distinct and fresh, s exact.
"""
import sys, time
from itertools import combinations
from math import gcd, lcm
from multiprocessing import Pool
from common import factor, F, min_cover, coverable_fast, divisors_gt1
from check_spectrum import min_fast   # referee's pinned MIN search, cross-checked vs min_cover for k<=9

EXPECTED = {5: {(6, 6)}, 6: {(7, 7)}, 7: {(8, 8)},
 8: {(5, 5), (5, 8), (6, 6), (6, 7), (7, 7), (7, 8), (9, 9)},
 9: {(5, 5), (5, 9), (6, 6), (6, 9), (7, 7), (7, 8), (7, 9), (8, 8), (8, 9), (9, 9), (10, 10)},
 10: {(5, 5), (5, 10), (6, 6), (6, 7), (6, 8), (6, 9), (6, 10), (7, 7), (7, 8), (7, 10),
      (8, 8), (8, 9), (8, 10), (9, 9), (9, 10), (10, 10), (11, 11)}}

def top_power_ok(D):
    N = lcm(*D)
    return all(sum(d % (p ** a) == 0 for d in D) >= p for p, a in factor(N).items())

def candidate_sets(k):
    out = []
    b = k - 1
    for N in range(2, 2 ** b + 1):
        if F(N) > b:
            continue
        div = divisors_gt1(N)
        for D in combinations(div, k):
            if lcm(*D) == N and top_power_ok(D):
                out.append(D)
    return out

def is_min(D):
    return D, min_fast(D) is not None

def rowmask(n, d, a):
    m = 0
    for x in range(a % d, n, d):
        m |= 1 << x
    return m

def all_covers(D):
    """All covering assignments of D (sorted), up to global translation."""
    D = tuple(sorted(D)); n = lcm(*D); full = (1 << n) - 1
    masks = [[rowmask(n, d, a) for a in range(d)] for d in D]
    pins = []; L = 1
    for d in D:
        pins.append(gcd(L, d)); L = lcm(L, d)
    tail = [sum(n // d for d in D[i:]) for i in range(len(D) + 1)]
    out = []
    def go(i, U, res):
        if n - U.bit_count() > tail[i]:
            return
        if i == len(D):
            if U == full:
                out.append(res)
            return
        for a in range(pins[i]):
            go(i + 1, U | masks[i][a], res + (a,))
    go(0, 0, ())
    return out

def min_subcover(rows, lo=1):
    """Exact least number of the given (a,d) rows covering a period."""
    n = lcm(*(d for a, d in rows)); full = (1 << n) - 1
    ms = [rowmask(n, d, a) for a, d in rows]
    tot = 0
    for m in ms:
        tot |= m
    assert tot == full, 'displayed output does not cover'
    def can(U, depth):
        if U == full:
            return True
        if depth == 0:
            return False
        x = ((U + 1) & ~U).bit_length() - 1
        bit = 1 << x
        for m in ms:
            if m & bit and can(U | m, depth - 1):
                return True
        return False
    for j in range(lo, len(ms) + 1):
        if can(0, j):
            return j

def moves(D):
    for e in D:
        A = e & -e
        if A == e or 2 * A in D or 2 * e in D:
            continue
        yield e, A, tuple(sorted((set(D) - {e}) | {2 * A, 2 * e}))

def pairs_for(args):
    D, catalog_by_size, k = args
    found = {}
    for e, A, X in moves(D):
        Xs = set(X)
        r = k + 1
        for j in range(5, k + 1):
            if any(set(S) <= Xs for S in catalog_by_size.get(j, ())):
                r = j; break
        if r == k + 1:
            found.setdefault((r, r), (D, e, 'IRR output'))
            continue
        idx = D.index(e)
        for Z in all_covers(D):
            for b in (0, 1):
                rows = [(a, d) for a, d in zip(Z, D) if d != e]
                rows += [((Z[idx] + b * e) % (2 * A), 2 * A), ((Z[idx] + (1 - b) * e) % (2 * e), 2 * e)]
                s = min_subcover(rows, lo=r)
                found.setdefault((r, s), (D, e, Z, b))
    return found

def part1(pool):
    t0 = time.time()
    catalog = {}
    for k in range(5, 11):
        cand = candidate_sets(k)
        mins = [D for D, ok in pool.map(is_min, cand, chunksize=8) if ok]
        catalog[k] = mins
        cat = {j: catalog[j] for j in catalog if j <= k}   # a covering subset of size k is possible
        res = pool.map(pairs_for, [(D, cat, k) for D in mins], chunksize=1)
        allp = {}
        for f in res:
            for key, w in f.items():
                allp.setdefault(key, w)
        print(f'k={k} candidates={len(cand)} MIN={len(mins)} pairs={sorted(allp)} '
              f'[{time.time()-t0:.0f}s]', flush=True)
        for key in sorted(allp):
            print('   ', key, allp[key], flush=True)
        assert set(allp) == EXPECTED[k], (k, sorted(allp))
    print('Part 1 PASS: joint lists agree with binary.py for k=5..10', flush=True)

WITNESSES = [  # (k, r, s, D, e, Z, b) copied from binary.log
 (8, 5, 5, (2, 3, 6, 8, 9, 12, 18, 72), 18, (0, 0, 1, 1, 2, 11, 5, 53), 0),
 (8, 5, 8, (2, 3, 6, 8, 9, 12, 18, 72), 18, (0, 0, 1, 1, 2, 11, 5, 53), 1),
 (8, 6, 6, (2, 3, 6, 8, 9, 18, 24, 36), 6, (0, 0, 1, 1, 2, 5, 5, 35), 1),
 (8, 6, 7, (2, 3, 6, 8, 9, 18, 24, 36), 6, (0, 0, 1, 1, 2, 5, 5, 35), 0),
 (8, 7, 7, (2, 3, 6, 8, 9, 18, 36, 72), 6, (0, 0, 1, 1, 2, 5, 35, 53), 0),
 (8, 7, 8, (2, 3, 6, 8, 9, 18, 36, 72), 6, (0, 0, 1, 1, 2, 5, 35, 53), 1),
 (9, 5, 5, (2, 3, 5, 6, 10, 12, 15, 20, 30), 30, (0, 0, 0, 1, 1, 5, 2, 3, 29), 1),
 (9, 5, 9, (2, 3, 5, 6, 10, 12, 15, 20, 30), 30, (0, 0, 0, 1, 1, 5, 2, 3, 29), 0),
 (9, 6, 6, (2, 3, 4, 6, 9, 16, 24, 36, 144), 36, (0, 0, 1, 1, 2, 3, 23, 23, 107), 1),
 (9, 6, 9, (2, 3, 4, 6, 9, 16, 24, 36, 144), 36, (0, 0, 1, 1, 2, 3, 23, 23, 107), 0),
 (9, 7, 7, (2, 3, 4, 9, 12, 16, 18, 48, 72), 12, (0, 0, 1, 1, 11, 3, 7, 43, 31), 1),
 (9, 7, 8, (2, 3, 4, 9, 12, 16, 18, 48, 72), 12, (0, 0, 1, 1, 11, 3, 7, 43, 31), 0),
 (9, 7, 9, (2, 3, 4, 9, 16, 18, 24, 36, 48), 36, (0, 0, 1, 1, 3, 7, 23, 31, 11), 0),
 (9, 8, 8, (2, 3, 4, 9, 12, 16, 18, 72, 144), 12, (0, 0, 1, 1, 11, 3, 7, 31, 139), 0),
 (9, 8, 9, (2, 3, 4, 9, 12, 16, 18, 72, 144), 12, (0, 0, 1, 1, 11, 3, 7, 31, 139), 1),
 (9, 9, 9, (2, 3, 5, 6, 10, 15, 20, 30, 60), 6, (0, 0, 0, 1, 1, 2, 3, 29, 53), 0),
]

def check_witness(w):
    k, r, s, D, e, Z, b = w
    A = e & -e
    idx = D.index(e)
    rows = [(a, d) for a, d in zip(Z, D) if d != e]
    rows += [((Z[idx] + b * e) % (2 * A), 2 * A), ((Z[idx] + (1 - b) * e) % (2 * e), 2 * e)]
    X = tuple(sorted(d for a, d in rows))
    assert len(set(X)) == k + 1
    assert min_cover(D) is not None
    # input cover with Z
    n = lcm(*D)
    assert all(any((x - a) % d == 0 for a, d in zip(Z, D)) for x in range(n))
    s2 = min_subcover(rows)
    r2 = next(j for j in range(1, k + 2) if any(coverable_fast(S) for S in combinations(X, j)))
    return w, r2, s2

def digit_family(k):
    """binary.py / Proof.md: k=a+2n+1, a in {3,4}, n>=2.  Returns rows, e."""
    a = 3 if k % 2 == 0 else 4
    n = (k - a - 1) // 2
    assert a + 2 * n + 1 == k and n >= 2
    rows = []; P = 1
    def step(p, labels, last=False):
        nonlocal P
        j = 0; q = P
        while q % p == 0:
            q //= p; j += 1
        j += 1
        ts = list(range(1, p)) + ([0] if last else [])
        assert len(ts) == len(labels)
        for t, d in zip(ts, labels):
            assert P % d == 0 and d % p != 0
            m = p ** j * d
            # x = t p^(j-1) mod p^j, x = 0 mod d  (CRT)
            x = next(x for x in range(m) if x % (p ** j) == t * p ** (j - 1) and x % d == 0)
            rows.append((x, m))
        P *= p
    step(2, [1]); step(3, [1, 2])
    for lev in range(2, a + 1):
        step(2, [3] if lev == 2 else [1])
    for lev in range(2, n + 1):
        step(3, [1, 2] + ([2 ** a] if lev == n else []), last=(lev == n))
    return rows, 2 * 3 ** n

def five_family(a):
    """binary.py: k=a+7, a>=5: rows 2,3,6,12, binary levels 3..a label 1,
    five rows 5d, d in (1,2,8,16,2^a), residues 0 mod d, bijective mod 5."""
    rows = []; P = 1
    def step(p, labels, ts):
        nonlocal P
        j = 0; q = P
        while q % p == 0:
            q //= p; j += 1
        j += 1
        for t, d in zip(ts, labels):
            m = p ** j * d
            x = next(x for x in range(m) if x % (p ** j) == t * p ** (j - 1) and x % d == 0)
            rows.append((x, m))
        P *= p
    step(2, [1], [1]); step(3, [1, 2], [1, 2]); step(2, [3], [1])
    for lev in range(3, a + 1):
        step(2, [1], [1])
    step(5, [1, 2, 8, 16, 2 ** a], [1, 2, 3, 4, 0])
    return rows, 10

def private_scan(rows):
    n = lcm(*(d for a, d in rows))
    hits = [0] * len(rows); priv = [False] * len(rows)
    cnt = bytearray(n); who = [0] * n
    for i, (a, d) in enumerate(rows):
        for x in range(a % d, n, d):
            cnt[x] = min(cnt[x] + 1, 2); who[x] = i
    assert all(cnt), 'not a cover'
    for x in range(n):
        if cnt[x] == 1:
            priv[who[x]] = True
    return all(priv)

def split_rows(rows, e, b):
    A = e & -e
    (a, _), = [(a, d) for a, d in rows if d == e]
    out = [(x, d) for x, d in rows if d != e]
    out += [((a + b * e) % (2 * A), 2 * A), ((a + (1 - b) * e) % (2 * e), 2 * e)]
    return out

def part3():
    for k in range(8, 17):
        rows, e = digit_family(k)
        D = [d for a, d in rows]; N = lcm(*D)
        assert len(set(D)) == k and k == 1 + F(N) and private_scan(rows)
        ss = set()
        for b in (0, 1):
            out = split_rows(rows, e, b)
            X = [d for a, d in out]
            assert len(set(X)) == k + 1
            ss.add(min_subcover(out, lo=5))
        print(f'  digit family k={k} N={N} e={e}: s over b = {sorted(ss)}', flush=True)
        assert ss == {5, k}
    for a in range(5, 10):
        rows, e = five_family(a)
        k = a + 7
        D = [d for x, d in rows]; N = lcm(*D)
        assert len(set(D)) == k and k == 1 + F(N) and private_scan(rows)
        ss = set()
        for b in (0, 1):
            out = split_rows(rows, e, b)
            assert len({d for x, d in out}) == k + 1
            ss.add(min_subcover(out, lo=5))
        print(f'  five-row family k={k} N={N}: s over b = {sorted(ss)}', flush=True)
        assert ss == {5, k - 2}
    print('Part 3 PASS', flush=True)

if __name__ == '__main__':
    which = sys.argv[1:] or ['2', '3', '1']
    t0 = time.time()
    if '2' in which:
        with Pool(12) as pool:
            for w, r2, s2 in pool.map(check_witness, WITNESSES):
                print('  witness', w[:3], 'recomputed r,s =', (r2, s2), flush=True)
                assert (r2, s2) == (w[1], w[2])
            # the (k+1,k+1) witnesses of binary.log: irreducible outputs
            for k, D, e in [(5, (2, 3, 4, 6, 12), 12), (6, (2, 3, 4, 6, 8, 24), 24),
                            (7, (2, 3, 4, 6, 8, 16, 48), 48), (8, (2, 3, 4, 6, 8, 9, 18, 72), 72),
                            (9, (2, 3, 4, 5, 6, 10, 15, 20, 30), 20),
                            (10, (2, 3, 4, 5, 6, 8, 10, 15, 20, 40), 40)]:
                A = e & -e
                X = tuple(sorted((set(D) - {e}) | {2 * A, 2 * e}))
                assert len(X) == k + 1 and min_cover(X) is not None
                assert not any(pool.map(coverable_fast, list(combinations(X, k))))
                print(f'  ({k+1},{k+1}) witness {D} split {e}: output MIN, no k-subset covers', flush=True)
        print(f'Part 2 PASS [{time.time()-t0:.0f}s]', flush=True)
    if '3' in which:
        part3()
    if '1' in which:
        with Pool(12) as pool:
            part1(pool)
    print(f'PASS [{time.time()-t0:.0f}s]')
