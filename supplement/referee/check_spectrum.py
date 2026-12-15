"""Independent recomputation for Astra's 10.4 spectrum claims (564c1da,
reviews/2026-12-13/erdos1189/Ozturk/spectrum.py, nine/Nine.py).

Written by the referee; imports nothing from Astra's code.  Uses common.py
(min_cover: point-driven MIN search; coverable_fast: row-ordered coverability
under arbitrary residues).

Parts
 A  For every set of k<=9 distinct moduli >1 with F(lcm) <= k-1 (Simpson only,
    NO top-power filter), decide MIN; for each MIN set decide whether some
    assignment has a private point in every row AND an uncovered point.
    Different method from Astra: the hole is translated to 0 (all residues
    nonzero), the first row is reduced by the unit group (a ~ ua), and no
    translation pinning is used.  Expect: no such set through 8, exactly the
    five listed cores at 9.
 B  k=11: every set with F(N) <= 9 (equality lemma) passing the top-power
    test, MIN decided by min_cover, and every 10-subset tested by
    coverable_fast.  Expect exactly the six listed sets.
 C  Supersets of the cores: t=1 for the 72-cores, t=1,2,3 for the 144-cores,
    with lcm multiplier m, F(m) <= t-1.  Expect no MIN superset.
 D  The size-12 seed: MIN witness, 11-row cover, all 66 double deletions
    not coverable.  Spot check: delta of one 11-separating set has no
    covering 9-subset (rho = 10).
 E  Explicit pointwise witnesses: a cover for each core, a private+hole
    assignment for each core, a MIN witness for each embedding.
"""
import sys, time
from itertools import combinations, product
from math import gcd, lcm
from multiprocessing import Pool
from common import factor, F, min_cover, coverable_fast, divisors_gt1

def top_power_ok(D):
    N = lcm(*D)
    for p, a in factor(N).items():
        q = p ** a
        if sum(d % q == 0 for d in D) < p:
            return False
    return True

def sets_with_budget(k, budget, top=False):
    """All k-sets of divisors >1 of N with lcm N, F(N) <= budget."""
    out = []
    for N in range(2, 2 ** budget + 1):
        if F(N) > budget:
            continue
        div = divisors_gt1(N)
        if len(div) < k:
            continue
        for D in combinations(div, k):
            if lcm(*D) == N and (not top or top_power_ok(D)):
                out.append(D)
    return out

def scan(rows):
    """Pointwise: cover Z and return (covered?, private-point modulus set)."""
    N = lcm(*(d for a, d in rows))
    priv = set(); holes = 0
    for x in range(N):
        h = [i for i, (a, d) in enumerate(rows) if (x - a) % d == 0]
        if not h:
            holes += 1
        elif len(h) == 1:
            priv.add(h[0])
    return holes, priv

def private_with_hole(D):
    """Assignment of D with every row private and the point 0 uncovered,
    or None.  Residues range over 1..d-1; first row up to units."""
    D = tuple(sorted(D))
    n = lcm(*D); k = len(D)
    full = (1 << n) - 1
    rowmask = {}
    def mask(d, a):
        key = (d, a)
        if key not in rowmask:
            m = 0
            for x in range(a, n, d):
                m |= 1 << x
            rowmask[key] = m
        return rowmask[key]
    first = sorted({gcd(a, D[0]) for a in range(1, D[0])})
    def go(i, U, V, used, res):
        if i == k:
            return res
        free = (full & ~U & ~1).bit_count()   # uncovered nonzero points
        if free < k - i:
            return None
        d = D[i]
        for a in (first if i == 0 else range(1, d)):
            r = mask(d, a)
            if r & ~U == 0:
                continue
            V2 = V | (U & r)
            if any(m & ~V2 == 0 for m in used):
                continue
            out = go(i + 1, U | r, V2, used + (r,), res + ((a, d),))
            if out is not None:
                return out
        return None
    return go(0, 0, 0, (), ())

def min_fast(D):
    """Second MIN test (row order by modulus, residue of row i pinned to
    [0, gcd(lcm of earlier rows, d_i)) by global translation; masks U (hit)
    and V (hit twice); prunes: every placed row keeps a private point, each
    pending row needs its own uncovered point, uncovered <= remaining capacity).
    Returns a witness assignment or None."""
    D = tuple(sorted(D)); n = lcm(*D); k = len(D); full = (1 << n) - 1
    ms = []
    for d in D:
        base = 0
        for x in range(0, n, d):
            base |= 1 << x
        ms.append(base)
    pins = []; L = 1
    for d in D:
        pins.append(gcd(L, d)); L = lcm(L, d)
    cap = [sum(n // d for d in D[i:]) for i in range(k + 1)]
    def go(i, U, V, used, res):
        unc = n - U.bit_count()
        if unc < k - i or unc > cap[i]:
            return None
        if i == k:
            return res
        for a in range(pins[i]):
            r = ms[i] << a
            if r & ~U == 0:
                continue
            V2 = V | (U & r)
            if any(m & ~V2 == 0 for m in used):
                continue
            out = go(i + 1, U | r, V2, used + (r,), res + ((a, D[i]),))
            if out is not None:
                return out
        return None
    return go(0, 0, 0, (), ())

CORES72 = [(2, 3, 8, 9, 12, 18, 24, 36, 72), (2, 6, 8, 9, 12, 18, 24, 36, 72)]
CORES144 = [(2, 3, 4, 9, 16, 18, 24, 36, 48), (2, 4, 6, 9, 16, 18, 24, 36, 48),
            (2, 4, 9, 12, 16, 18, 24, 36, 48)]

def partA_one(D):
    w = min_cover(D)
    if w is None:
        return (D, False, None)
    return (D, True, private_with_hole(D))

def partB_one(D):
    w = min_fast(D)
    if w is None:
        return (D, False, False)
    red = any(coverable_fast(S) for S in combinations(D, len(D) - 1))
    return (D, True, red)

def crosscheck_one(D):
    return (D, (min_fast(D) is None) == (min_cover(D) is None))

def partC_one(D):
    if not top_power_ok(D):          # necessary for MIN (vary a top digit)
        return (D, False)
    return (D, min_fast(D) is not None)

def main():
    t0 = time.time()
    with Pool(12) as pool:
        # ---- A
        print('A: MIN sets with a private+hole assignment (no top-power filter)')
        found9 = set()
        for k in range(5, 10):
            pool_k = sets_with_budget(k, k - 1)
            res = pool.map(partA_one, pool_k, chunksize=4)
            mins = [r for r in res if r[1]]
            holes = [r for r in mins if r[2] is not None]
            print(f'  k={k} sets={len(pool_k)} MIN={len(mins)} private+hole={len(holes)} '
                  f'[{time.time()-t0:.0f}s]', flush=True)
            for D, _, w in holes:
                h, priv = scan(w)
                assert h > 0 and len(priv) == len(w), (D, w)
                print('   ', D, 'witness', w, flush=True)
            if k <= 8:
                assert not holes
            else:
                found9 = {D for D, _, _ in holes}
        assert found9 == set(CORES72 + CORES144), found9
        cc = [D for k in range(5, 10) for D in sets_with_budget(k, k - 1)]
        agree = pool.map(crosscheck_one, cc, chunksize=8)
        assert all(ok for _, ok in agree)
        print(f'  min_fast agrees with min_cover on all {len(cc)} sets with k<=9', flush=True)
        print('  A PASS: none through 8, exactly the five cores at 9', flush=True)

        # ---- E (covers of the cores)
        for S in CORES72 + CORES144:
            w = min_cover(S)
            h, priv = scan(w)
            assert h == 0 and len(priv) == 9
            print('  E core cover', w, flush=True)

        # ---- C
        print('C: supersets of the cores (top-power filter, then min_fast)')
        jobs = []
        for S in CORES72 + CORES144:
            L = lcm(*S)
            tmax = 1 if L == 72 else 3
            for t in range(1, tmax + 1):
                mults = [m for m in range(1, 2 ** max(t - 1, 0) + 1) if F(m) <= t - 1]
                for m in mults:
                    M = m * L
                    pool_d = [d for d in divisors_gt1(M) if d not in S]
                    for T in combinations(pool_d, t):
                        D = tuple(sorted(S + T))
                        if lcm(*D) == M:
                            jobs.append((S, t, D))
        res = pool.map(partC_one, [D for _, _, D in jobs], chunksize=4)
        bad = [D for D, ok in res if ok]
        print(f'  supersets tested={len(jobs)} MIN={len(bad)} [{time.time()-t0:.0f}s]', flush=True)
        assert not bad
        print('  C PASS', flush=True)

        # ---- B
        print('B: k=11, F(N)<=9, top powers')
        pool_11 = sets_with_budget(11, 9, top=True)
        res = pool.map(partB_one, pool_11, chunksize=2)
        mins = [r for r in res if r[1]]
        sep = sorted(D for D, m, red in res if red)
        print(f'  sets={len(pool_11)} MIN={len(mins)} separating={len(sep)} '
              f'[{time.time()-t0:.0f}s]', flush=True)
        expected = sorted({tuple(sorted(S + T)) for S in CORES72
                           for T in combinations((16, 48, 144), 2)})
        for D in sep:
            print('   ', D, flush=True)
        assert sep == expected
        for D in sep:
            w = min_cover(D)
            h, priv = scan(w)
            assert h == 0 and len(priv) == 11
            assert any(set(S) <= set(D) for S in CORES72)
            assert not any(coverable_fast(S) for S in combinations(D, 8))
        print('  B PASS: exactly six, each with rho=9', flush=True)

    # ---- D
    D = (2, 3, 5, 8, 10, 12, 15, 20, 24, 30, 40, 120)
    w = min_cover(D)
    h, priv = scan(w); assert h == 0 and len(priv) == 12
    assert coverable_fast(D[:-1])
    assert not any(coverable_fast(S) for S in combinations(D, 10))
    print('D: seed MIN', w, '; 11-subset covers; 66 double deletions fail', flush=True)
    X = (2, 3, 8, 9, 12, 16, 18, 24, 36, 48, 72)
    dX = tuple(sorted({2} | {2 * d for d in X}))
    assert min_cover(dX) is not None
    assert any(coverable_fast(S) for S in combinations(dX, 10))
    assert not any(coverable_fast(S) for S in combinations(dX, 9))
    print('D: delta of', X, 'is MIN with rho=10', flush=True)
    print(f'PASS [{time.time()-t0:.0f}s]')

if __name__ == '__main__':
    main()
