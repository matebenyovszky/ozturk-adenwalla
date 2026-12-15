"""Cross-validate the decision procedures of covlib on random small modulus sets."""
import random, sys, time
from math import lcm
from covlib import (is_min_pt, is_min_row, is_min_naive, hole_row, hole_naive, is_cover_pt,
                    min_assignment_pt, verify_min_assignment)

random.seed(20261213)
Ls = [12, 16, 18, 20, 24, 30, 36, 48, 60, 72]
t0 = time.time()
stats = dict(sets=0, min=0, hole=0, cover=0, naive=0)
for trial in range(4000):
    L = random.choice(Ls)
    divs = [d for d in range(2, L + 1) if L % d == 0]
    k = random.randint(3, min(8, len(divs)))
    D = tuple(sorted(random.sample(divs, k)))
    a = is_min_pt(D)
    b = is_min_row(D)
    c = is_min_naive(D) if lcm(*D) <= 48 and k <= 7 else b
    assert a == b == c, (D, a, b, c)
    if a:
        assert verify_min_assignment(min_assignment_pt(D)), D
    h1 = hole_row(D)
    h2 = hole_naive(D) if lcm(*D) <= 48 and k <= 7 else h1
    assert h1 == h2, (D, h1, h2)
    cv = is_cover_pt(D)
    if a:
        assert cv
    stats["naive"] += lcm(*D) <= 48 and k <= 7
    stats["sets"] += 1; stats['min'] += a; stats['hole'] += h1; stats['cover'] += cv
print('random cross-check', stats, 'seconds', round(time.time() - t0, 1))

# Known facts from the draft (Example ex:11) checked by the independent sieve.
tab = {2: 0, 3: 0, 8: 1, 9: 1, 12: 11, 18: 7, 24: 5, 36: 13, 72: 31, 16: 3, 144: 139}
assert verify_min_assignment(tab)
M11 = tuple(sorted(tab))
assert is_min_pt(M11) and is_min_row(M11)
assert is_cover_pt((2, 3, 8, 9, 12, 18, 24, 36, 72))
print('M11 MIN, M11 minus {16,144} covers: ok')
print('PASS')

# cover_row versus is_cover_pt, and hole witnesses
from covlib import cover_row, WITNESS, verify_hole_assignment
random.seed(7)
n = 0
for trial in range(3000):
    L = random.choice(Ls)
    divs = [d for d in range(2, L + 1) if L % d == 0]
    k = random.randint(3, min(8, len(divs)))
    D = tuple(sorted(random.sample(divs, k)))
    assert cover_row(D) == is_cover_pt(D), D
    if hole_row(D):
        assert verify_hole_assignment(WITNESS[(D, True)]), D
    n += 1
print('cover_row == is_cover_pt and hole witnesses verified on', n, 'random sets')
print('PASS2')
