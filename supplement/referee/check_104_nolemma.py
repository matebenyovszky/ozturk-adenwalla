"""10.4, second reduction (Claude review): search for a MIN-but-not-IRR set with
k <= 10 WITHOUT the equality lemma (F(N)=k-1 => IRR) that both of Astra's
searches and check_104.py rely on.  Only Simpson's published inequality
k >= 1+F(N) for minimal covers is used (to make the search finite); this is
re-derived in REVIEW.md and is Simpson (1985) / Jenkin-Simpson.

For every k <= 10 and every set D of k divisors (>1) of some n with lcm D = n and
F(n) <= k-1: decide MIN (point-driven search) and, for every MIN set, decide by
brute force whether some (k-1)-subset covers with any residues.
Also records the equality-case MIN sets, which the lemma says must all be IRR.
Run: python -B check_104_nolemma.py            (k=2..10, MIN decided for all sets)
     python -B check_104_nolemma.py 10 --fast  (k=10, MIN decided only for reducible sets passing the
                                                top-power condition, proved in top_power_ok)
"""
import time
from itertools import combinations
from math import lcm
import sys
FAST = '--fast' in sys.argv
KS = [int(a) for a in sys.argv[1:] if a.isdigit()] or list(range(2, 11))
from common import factor, F, min_cover, coverable, coverable_fast, divisors_gt1, is_min_cover


def top_power_ok(D):
    """Elementary necessary condition for MIN (not the F<=k-2 reduction):
    if p^a || lcm D then at least p moduli are divisible by p^a.  Proof: take a
    private point z of a row with p^a | m; the p points z + j*N/p (j<p) differ
    only in the top p-digit; rows with p^a not dividing their modulus see them
    all as z, hence cover none; a row divisible by p^a covers at most one."""
    N = lcm(*D)
    for p, a in factor(N).items():
        if sum(1 for m in D if m % p ** a == 0) < p:
            return False
    return True


def one(D):
    # Order of tests is irrelevant to soundness: a separating example must be
    # BOTH MIN and reducible.  For k=10 we test reducibility first (cheap) and
    # decide MIN only for reducible sets ("fast" mode); for k<=9 both are decided.
    red = any((coverable_fast if FAST else coverable)(E) for E in combinations(D, len(D) - 1))
    if FAST and not red:
        return D, None, False
    if FAST and not top_power_ok(D):
        return D, False, red
    w = min_cover(D)
    if w is None:
        return D, False, red
    assert is_min_cover(w)
    return D, True, red


def main(pool):
    t0 = time.time()
    total_sep = 0
    for k in KS:
        sets = []
        for n in range(2, 2 ** (k - 1) + 1):
            if F(n) > k - 1:
                continue
            dv = divisors_gt1(n)
            for D in combinations(dv, k):
                if lcm(*D) == n:
                    sets.append(D)
        res = []
        for i, r in enumerate(pool.imap_unordered(one, sets, chunksize=8), 1):
            res.append(r)
            if i % 4000 == 0:
                print("   k=%d progress %d/%d (%.0fs)" % (k, i, len(sets), time.time() - t0), flush=True)
        mins = sum(1 for r in res if r[1])
        eq_min = sum(1 for D, m, r in res if m and F(lcm(*D)) == k - 1)
        nred = sum(1 for D, m, r in res if r)
        sep = [D for D, m, r in res if m and r]
        total_sep += len(sep)
        print("k=%2d sets(F<=k-1) %6d  reducible %6d  MIN %5d (equality %5d)%s  MIN-but-reducible %d  (%.0fs)"
              % (k, len(sets), nred, mins, eq_min, " [MIN decided only for reducible sets]" if FAST else "",
                 len(sep), time.time() - t0), flush=True)
        for D in sep[:5]:
            print("   separating:", D)
    assert total_sep == 0
    print("PASS")


if __name__ == "__main__":
    from multiprocessing import Pool
    with Pool(12) as pool:
        main(pool)
