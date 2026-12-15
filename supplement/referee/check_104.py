"""Independent checks for Astra's answer to Ozturk Problem 10.4 (Claude review).
Run: python -B check_104.py

MIN(D): some residues on D cover Z with every row owning a private point.
IRR(D): D covers with some residues and no proper subset covers with any residues.

1. The 11-element example and its 9-element re-covering, checked over Z/144.
2. Delta propagation to sizes 12..15 checked directly (not by the lemma).
3. Exhaustive k<=10: all D with F(lcm D)<=k-2 (equality F=k-1 is the
   hand-proved Simpson-equality lemma), point-driven MIN search (different
   from Astra's), and every (k-1)-subset tested for coverability.
   NO support filter (p rows per top power) is used.
4. Empirical test of the equality lemma (F=k-1: MIN => IRR) for k<=8.
5. Positive control: at k=11, N=144 the same pipeline finds MIN-not-IRR sets.
"""
import sys, time
POOL = None
from itertools import combinations
from math import lcm
from common import factor, F, covers_with, is_min_cover, coverable, min_cover, divisors_gt1


def example():
    R = [(0, 2), (0, 3), (1, 8), (1, 9), (11, 12), (7, 18), (5, 24), (13, 36), (31, 72), (3, 16), (139, 144)]
    S = [(0, 2), (0, 3), (1, 8), (1, 9), (11, 12), (7, 18), (5, 24), (31, 36), (13, 72)]
    assert len({m for a, m in R}) == 11 and all(m > 1 for a, m in R)
    assert is_min_cover(R)
    holes, _ = covers_with(S, 144)
    assert not holes
    assert {m for a, m in S} < {m for a, m in R} and len({m for a, m in S}) == 9
    # negative control: S with the ORIGINAL residues on 36,72 does not cover
    holes, _ = covers_with(R[:9], 144)
    assert holes == [67, 139], holes
    print("example: 11-set is a minimal cover; 9 of its moduli cover with new residues")
    rows = R
    for j in range(1, 5):
        rows = [(0, 2)] + [(2 * a + 1, 2 * m) for a, m in rows]
        sub = list(S)
        for _ in range(j):
            sub = [(0, 2)] + [(2 * a + 1, 2 * m) for a, m in sub]
        assert len({m for a, m in rows}) == len(rows) == 11 + j
        assert is_min_cover(rows)
        assert not covers_with(sub)[0]
        assert {m for a, m in sub} < {m for a, m in rows}
        print("  delta^%d: size %d MIN, proper subset of size %d covers" % (j, len(rows), len(sub)))


def candidate_sets(k, fmax, fmin=0, only_n=None):
    for n in range(2, 2 ** max(fmax, 1) + 2):
        if only_n and n != only_n:
            continue
        f = F(n)
        if not (fmin <= f <= fmax):
            continue
        dv = divisors_gt1(n)
        if len(dv) < k:
            continue
        for D in combinations(dv, k):
            if lcm(*D) == n:
                yield n, D


def _one(D):
    k = len(D)
    w = min_cover(D)
    if w is None:
        return D, False, None
    assert is_min_cover(w) and sorted(m for a, m in w) == list(D)
    red = [E for E in combinations(D, k - 1) if coverable(E)]
    return D, True, (red[0] if red else None)


def scan(k, fmax, fmin=0, only_n=None, pool=None):
    sets = [D for n, D in candidate_sets(k, fmax, fmin, only_n)]
    res = pool.map(_one, sets, chunksize=1) if pool else map(_one, sets)
    tried = mins = sep = 0
    found = []
    for D, ismin, red in res:
        tried += 1
        mins += ismin
        if red is not None:
            sep += 1
            found.append((D, red))
    return tried, mins, sep, found


def main():
    t0 = time.time()
    example()
    # negative control for coverable(): a known non-covering set and a covering one
    assert not coverable((3, 4, 6, 12, 8)) and coverable((2, 3, 4, 6, 12))
    print("\nExhaustive k<=10 with F(N)<=k-2 (no support filter):")
    expect_min = {9: 2, 10: 28}
    for k in range(2, 11):
        tried, mins, sep, found = scan(k, k - 2, pool=POOL)
        print("k=%d candidate sets %d  MIN sets %d  MIN but reducible %d  (%.0fs)" % (k, tried, mins, sep, time.time() - t0))
        assert sep == 0
        assert mins == expect_min.get(k, 0)
    print("\nEquality-lemma test, F(N)=k-1, k<=8:")
    for k in range(2, 9):
        tried, mins, sep, found = scan(k, k - 1, fmin=k - 1, pool=POOL)
        print("k=%d sets %d  MIN %d  MIN-but-reducible %d" % (k, tried, mins, sep))
        assert sep == 0
    print("\nPositive control k=11, N=144 (the example's moduli + 11 other 11-subsets of divisors of 144):")
    import random
    random.seed(0)
    allsets = [D for n, D in candidate_sets(11, 10, only_n=144)]
    ex = (2, 3, 8, 9, 12, 16, 18, 24, 36, 72, 144)
    sample = [ex] + random.sample([D for D in allsets if D != ex], 11)
    res = POOL.map(_one, sample, chunksize=1) if POOL else list(map(_one, sample))
    for D, ismin, red in res:
        print("  ", D, "MIN" if ismin else "not MIN", ("reducible via %s" % (red,)) if red else "")
    assert res[0][1] and res[0][2] is not None
    print("PASS (%.0fs)" % (time.time() - t0))


if __name__ == "__main__":
    from multiprocessing import Pool
    with Pool(12) as POOL:
        main()
