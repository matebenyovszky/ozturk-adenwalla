"""Brute-force test of the block lemma (Codex deletion.tex, Lemma lem:block).

For modulus sets D (no IRR assumption), e in D, u in {2,3,4} and distinct divisors h_1..h_u of
E = e / e_u, the block is B = {u e_u h_i}, D' = (D - {e}) | B.  Prediction:
    M(D') = { T : T in M(D), e not in T } | { (T - {e}) | B : T in M(D), e in T }.
M(.) is computed directly (all subsets, MIN decided by the point-driven search).
Categories: g = gcd(u, N/e) (lemma needs g = 1); h-type 'std' (1 and E among h),
'E' (E but not 1), 'noE' (E not among h).  Collisions of B with D - {e} are skipped.
"""
import random, sys, time
from itertools import combinations
from math import gcd, lcm
from collections import Counter
from covlib import min_family, is_min_row

from m11_family import upart

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
NSETS = int(sys.argv[2]) if len(sys.argv) > 2 else 150
t0 = time.time()


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


fam_cache = {}


def fam(D):
    D = tuple(sorted(D))
    if D not in fam_cache:
        fam_cache[D] = set(min_family(D))
    return fam_cache[D]


def check(D, e, u, hs):
    N = lcm(*D)
    eu = upart(e, u)
    E = e // eu
    B = [u * eu * h for h in hs]
    rest = set(D) - {e}
    if set(B) & rest or len(set(B)) < u:
        return None
    Dp = tuple(sorted(rest | set(B)))
    pred = set()
    for T in fam(D):
        pred.add(T if e not in T else frozenset((T - {e}) | set(B)))
    actual = fam(Dp)
    g = gcd(u, N // e)
    htype = 'std' if (1 in hs and E in hs) else ('E' if E in hs else 'noE')
    nontriv = any(e in T for T in fam(D))
    return g, htype, actual == pred, nontriv, Dp, pred, actual


stats = Counter()
examples = {}
Ls = [12, 18, 20, 24, 30, 36, 40, 48, 60, 72]
pool = []
# Seeds: random subsets with a MIN member, plus structured sets from the draft.
structured = [(2, 3, 6, 8, 9, 12, 18, 72), (2, 3, 4, 6, 12), (2, 3, 8, 9, 12, 18, 24, 36, 72),
              (2, 3, 8, 9, 12, 16, 18, 24, 36, 72, 144)]
tries = 0
while len(pool) < NSETS and tries < 50 * NSETS:
    tries += 1
    L = random.choice(Ls)
    dv = divisors(L)[1:]
    k = random.randint(4, min(8, len(dv)))
    D = tuple(sorted(random.sample(dv, k)))
    if fam(D):
        pool.append(D)
for D in structured + pool:
    N = lcm(*D)
    big = len(D) >= 9
    for e in D:
        for u in (2, 3, 4):
            if big and u == 4:
                continue
            eu = upart(e, u)
            E = e // eu
            dE = divisors(E)
            if len(dE) < u:
                continue
            hsets = list(combinations(dE, u))
            if big:
                hsets = [h for h in hsets if 1 in h and E in h][:1]
            elif len(hsets) > 6:
                hsets = random.sample(hsets, 6)
            for hs in hsets:
                if lcm(*D) * u > 720 and not big:
                    continue
                r = check(D, e, u, hs)
                if r is None:
                    stats['skipped(collision)'] += 1
                    continue
                g, ht, ok, nontriv, Dp, pred, actual = r
                key = (f'g={"1" if g == 1 else ">1"}', ht, 'e in some MIN member' if nontriv else 'trivial')
                stats[key + (('bijection holds' if ok else 'FAILS'),)] += 1
                if not ok and key not in examples:
                    examples[key] = (D, e, u, hs, Dp,
                                     sorted(map(sorted, actual - pred)), sorted(map(sorted, pred - actual)))
for k_, v in sorted(stats.items(), key=str):
    print(k_, v)
print('first failure per category (D, e, u, h, D\', in M(D\') not predicted, predicted not in M(D\')):')
for k_, v in examples.items():
    print(' ', k_, v)
bad = [k_ for k_ in stats if isinstance(k_, tuple) and k_[0] == 'g=1' and k_[1] in ('std', 'E') and k_[3] == 'FAILS']
print('sets tested', len(structured) + len(pool), 'seconds', round(time.time() - t0, 1))
print('LEMMA COUNTEREXAMPLE FOUND' if bad else 'no counterexample with g=1 and E among h')
