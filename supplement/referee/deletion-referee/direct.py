"""Direct check of 'every MIN, non-IRR set of size k has a MIN (k-1)-subset' for k = 11 (and 12).

No core/height reduction: enumerate ALL k-sets M with F(lcm M) <= k-2 (Corollary cor:slack of the
draft: MIN and not IRR forces this) satisfying the top-power condition; decide MIN; for each MIN
set look for a MIN (k-1)-subset; if none, decide whether some (k-1)-subset covers (then M would
be a failure).  Primes: F <= k-2 <= 10 allows p <= 11, but 11 needs F(11)=10 and a single prime
power 11 cannot carry p=11 multiples among divisors of 11 * (F budget 0) -> excluded by top-power.
"""
import sys, time
from itertools import combinations, product
from math import lcm
from covlib import is_min_row, is_min_pt, cover_row, F, top_power_ok

k = int(sys.argv[1]) if len(sys.argv) > 1 else 11
t0 = time.time()
maxF = k - 2
Ls = set()
for a, b, c, d, e in product(range(maxF + 1), range(maxF // 2 + 1), range(maxF // 4 + 1),
                             range(maxF // 6 + 1), range(maxF // 10 + 1)):
    if a + 2 * b + 4 * c + 6 * d + 10 * e <= maxF:
        Ls.add(2 ** a * 3 ** b * 5 ** c * 7 ** d * 11 ** e)
Ls.discard(1)
ncand = nmin = 0
nonirr = []
fail = []
for L in sorted(Ls):
    dv = [m for m in range(2, L + 1) if L % m == 0]
    if len(dv) < k:
        continue
    for M in combinations(dv, k):
        if lcm(*M) != L or not top_power_ok(M):
            continue
        ncand += 1
        if not is_min_row(M):
            continue
        nmin += 1
        subs = [tuple(x for x in M if x != m) for m in M]
        good = [m for m, S in zip(M, subs) if is_min_row(S)]
        if good:
            nonirr.append((M, good))
        elif any(cover_row(S) for S in subs):
            fail.append(M)
    print(f'  L={L} done, cand={ncand} MIN={nmin} t={time.time() - t0:.0f}s', flush=True)
# cross-check the MIN sets found with the point-driven method
for M, good in nonirr:
    assert is_min_pt(M)
    assert good == [m for m in M if is_min_pt(tuple(x for x in M if x != m))]
print(f'k={k}: candidates(F<=k-2, top-power)={ncand} MIN={nmin} '
      f'MIN with a MIN (k-1)-subset={len(nonirr)} failures={fail}')
for M, good in nonirr:
    print('  ', M, 'successful single deletions:', good)
print('PASS' if not fail else 'FAIL', f'{time.time() - t0:.0f}s')
