"""Test 1: Codex's binary monotonicity move, claim (a).

For an IRR set M with N = lcm M and A = 2-part of N:
  * if A > 1 pick e in M with v2(e) = v2(N) and e != A (so e = A d, d odd > 1);
  * if A = 1 pick any e.
Replace e by 2A_e and 2e (A_e = 2-part of e).  Claim: result IRR, size |M|+1, gain (d-1)/(2e) > 0.

Pool: all IRR sets whose lcm divides N for N in NLIST (exhaustive enumeration of the minimal
coverable subsets of the nontrivial divisors of N), plus Ozturk's Table 1 maximisers k <= 13.
Negative control: the same move with v2(e) < v2(N) (Codex's move does NOT allow this);
we expect some failures, showing the checker can detect non-IRR outputs.
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import lcm
from functools import reduce
from cover import coverable, irreducible, S, classify_subsets_parallel, ENGINE

NLIST = [12, 24, 36, 48, 60, 72, 96, 120, 144]
OZ = [
    (2, 3, 4, 6, 12), (2, 3, 4, 6, 8, 24), (2, 3, 4, 6, 8, 16, 48), (2, 3, 4, 6, 8, 9, 18, 72),
    (2, 3, 4, 5, 6, 10, 15, 20, 30), (2, 3, 4, 5, 6, 8, 10, 15, 20, 40),
    (2, 3, 4, 5, 6, 8, 10, 15, 16, 20, 80), (2, 3, 4, 5, 6, 8, 9, 10, 15, 18, 20, 360),
    (2, 3, 4, 5, 6, 8, 9, 10, 15, 16, 18, 20, 720),
]
TAB = [Fr(4, 3), Fr(17, 12), Fr(35, 24), Fr(14, 9), Fr(17, 10), Fr(109, 60), Fr(28, 15),
       Fr(353, 180), Fr(91, 45), Fr(739, 360), Fr(2243, 1080), Fr(907, 420), Fr(1859, 840),
       Fr(2921, 1260), Fr(5977, 2520)]


def check_two_ways(newset):
    """(IRR using Simpson recursion + DFS + MILP fallback, IRR with no Simpson: DFS + MILP)"""
    a = irreducible(sorted(newset), budget=300, use_milp=True)
    b = irreducible(sorted(newset), use_simpson=False, budget=300, use_milp=True)
    return a, b





def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def irr_subsets(N):
    D = [d for d in range(2, N + 1) if N % d == 0]
    status, irr, und = classify_subsets_parallel(D)
    assert und == 0
    return [tuple(D[i] for i in range(len(D)) if mask >> i & 1) for mask in irr]


def binary_move(M, e):
    A_e = 2 ** v2(e)
    new = (set(M) - {e}) | {2 * A_e, 2 * e}
    return new, 2 * A_e, 2 * e


def main():
    from multiprocessing import Pool
    t0 = time.time()
    pool = set()
    for N in NLIST:
        sets = irr_subsets(N)
        print(f"N={N}: {len(sets)} IRR sets with lcm | N  [{time.time()-t0:.0f}s]", flush=True)
        pool.update(sets)
    for M in OZ:
        pool.add(tuple(sorted(M)))
    pool = sorted(pool, key=lambda M: (len(M), M))
    print("pool size", len(pool), "sizes", sorted({len(M) for M in pool}), flush=True)

    moves, negs = [], []
    two_rows_ok = 0
    for M in pool:
        N = reduce(lcm, M)
        a = v2(N)
        full = [m for m in M if v2(m) == a]
        if a > 0:
            assert len(full) >= 2, ("fewer than two rows with full 2-part", M)
            two_rows_ok += 1
            choices = [m for m in full if m != 2 ** a]
            assert choices, M
        else:
            choices = list(M)
        for e in choices:
            new, x1, x2 = binary_move(M, e)
            assert x1 not in M and x2 not in M and x1 != x2, (M, e)
            assert len(new) == len(M) + 1
            d = e // 2 ** v2(e)
            gain = S(new) - S(M)
            assert gain == Fr(d - 1, 2 * e) and gain > 0, (M, e)
            moves.append((M, e, tuple(sorted(new))))
        for e in M:
            if v2(e) < a:
                new, x1, x2 = binary_move(M, e)
                if len(new) == len(M) + 1:
                    negs.append((M, e, tuple(sorted(new))))
    print(f"admissible moves: {len(moves)}; negative-control moves: {len(negs)}", flush=True)
    with Pool(12) as P:
        res = P.map(check_two_ways, [t[2] for t in moves], chunksize=2)
        nres = P.map(check_two_ways, [t[2] for t in negs], chunksize=2)
    bad = [(t, r) for t, r in zip(moves, res) if r != (True, True)]
    for t, r in bad[:10]:
        print("NOT CONFIRMED", t, r)
    nfail = [(t, r) for t, r in zip(negs, nres) if r[0] is False]
    agree = sum(1 for r in nres if r[0] == r[1])
    print(f"(a) admissible binary moves: {len(moves)}; IRR confirmed by both methods: "
          f"{sum(1 for r in res if r == (True, True))}")
    print(f"(a) IRR sets with even lcm, all with >= 2 rows of full 2-part: {two_rows_ok}")
    print(f"negative control (v2(e) < v2(N)): {len(negs)} moves, {len(nfail)} give non-IRR sets; "
          f"the two methods agree on {agree}/{len(negs)}")
    if nfail:
        print("  example:", nfail[0][0])
    assert not bad and nfail
    for M in OZ:
        k = len(M)
        N = reduce(lcm, M)
        a = v2(N)
        best = max(S(binary_move(M, e)[0]) for e in M if v2(e) == a and e != 2 ** a)
        assert best <= TAB[k + 1 - 5], (M, best)
        print(f"k={k}: S_max={TAB[k-5]}  best move -> {best}  S_max(k+1)={TAB[k+1-5]}"
              f"{'  (attained)' if best == TAB[k+1-5] else ''}")
    assert all(TAB[i + 1] > TAB[i] for i in range(len(TAB) - 1))
    print("Ozturk Table 1 is strictly increasing for k = 5..19")
    print("decision engines used (main process only):", ENGINE)
    print(f"PASS  ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
