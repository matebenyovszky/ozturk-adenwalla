"""Independent re-implementation of the finite part of Codex's deletion theorem (sizes 11, 12).

Step 0  validation: MIN counts among k-sets with F(lcm) <= k-1, k = 5..9 (expect 1,4,15,65,318,
        Oeztuerk Prop. 9.2 / draft Prop. finite(1)).
Step 1  cores: j-sets S (j <= 10), F(lcm S) <= j-1, lcm S = L, that are MIN and pass the hole test
        (residues with every row private and an uncovered point).  Codex: 0 for j<=8, 5, 53.
Step 2  extension: for k in {11,12}, every core S with d = k-j >= 2, every q with F(q) <= d-1,
        N = qL, every d-set of further divisors > 1 of N with lcm = N; keep MIN sets.
        Codex: 6 and 65 distinct sets.
Step 3  for each such set, list the single deletions leaving a MIN set (Codex: always >= 1).
MIN: row-ordered search; point-driven re-check of all positives, of all negatives for j<=9 and a
sample at j=10, and of every extension candidate and deletion (both must agree).
Writes extension_sets.json with the labelled sets and their successful deletions.
"""
import json, random, sys, time
from itertools import combinations, product
from math import lcm, prod
from covlib import (is_min_row, is_min_pt, hole_row, F, top_power_ok, WITNESS,
                    min_assignment_pt, verify_min_assignment, verify_hole_assignment)
random.seed(1189)

t0 = time.time()


def divisors(n):
    return [d for d in range(2, n + 1) if n % d == 0]


def periods(maxF):
    out = []
    for a, b, c, d in product(range(maxF + 1), range(maxF // 2 + 1), range(maxF // 4 + 1),
                              range(maxF // 6 + 1)):
        if a + 2 * b + 4 * c + 6 * d <= maxF:
            out.append(2 ** a * 3 ** b * 5 ** c * 7 ** d)
    return sorted(set(out) - {1})


def min_both(T):
    a = is_min_row(T)
    b = is_min_pt(T)
    assert a == b, T
    return a


def candidates(j):
    """All j-sets of divisors > 1 with lcm L and F(L) <= j-1 (primes 2,3,5,7 suffice for j<=10)."""
    for L in periods(j - 1):
        if F(L) > j - 1:
            continue
        for S in combinations(divisors(L), j):
            if lcm(*S) == L:
                yield S


# Step 0 + Step 1.  Primary MIN test: row-ordered.  Every positive is re-decided by the
# point-driven search and certified by a sieve-checked assignment; negatives are re-decided by the
# point-driven search for all j <= 9 and for a random sample of 3000 at j = 10.  Hole positives are
# certified by a sieve-checked assignment.
cores = []
for j in range(1, 11):
    ncand = nmin = ncore = nneg_checked = 0
    for S in candidates(j):
        ncand += 1
        if not top_power_ok(S):
            continue
        r = is_min_row(S)
        if r:
            assert is_min_pt(S) and verify_min_assignment(min_assignment_pt(S)), S
        elif j <= 9 or random.random() < 3000 / 28457:
            assert not is_min_pt(S), S
            nneg_checked += 1
        if r:
            nmin += 1
            if hole_row(S):
                assert verify_hole_assignment(WITNESS[(S, True)]), S
                ncore += 1
                cores.append(S)
    print(f'j={j}: candidates(F<=j-1)={ncand} MIN={nmin} cores={ncore}'
          f' (non-MIN re-decided by point search: {nneg_checked})  t={time.time() - t0:.0f}s',
          flush=True)
print('cores of size 9:', [c for c in cores if len(c) == 9], flush=True)

# Step 2 + 3
result = {}
for k in (11, 12):
    found = set()
    for S in cores:
        d = k - len(S)
        if d < 2:
            continue
        L = lcm(*S)
        qs = [q for q in range(1, 2 ** (d - 1) + 1) if F(q) <= d - 1]
        for q in qs:
            N = q * L
            pool = [m for m in divisors(N) if m not in S]
            for extra in combinations(pool, d):
                T = tuple(sorted(S + extra))
                if lcm(*T) != N or not top_power_ok(T):
                    continue
                if min_both(T):
                    found.add(T)
    dels = {}
    for T in sorted(found):
        ok = [m for m in T if min_both(tuple(x for x in T if x != m))]
        dels[T] = ok
    print(f'k={k}: distinct MIN supersets of cores = {len(found)};'
          f' min #successful single deletions = {min(map(len, dels.values()))};'
          f' sets with none = {[T for T, v in dels.items() if not v]}  t={time.time() - t0:.0f}s',
          flush=True)
    result[k] = {' '.join(map(str, T)): v for T, v in dels.items()}
json.dump(result, open('extension_sets.json', 'w'), indent=0)
json.dump([list(c) for c in sorted(cores)], open('extension_cores.json', 'w'))
print('PASS' if all(all(v for v in r.values()) for r in result.values()) else 'FAIL')
