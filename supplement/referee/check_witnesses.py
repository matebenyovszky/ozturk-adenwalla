"""Pointwise check of the explicit systems used in the note's proof of
Theorem 2 (spectrum), and of the period-lifting lemma applied repeatedly.
Referee code; no imports from Astra."""
from math import lcm, gcd
from common import coverable_fast

def check_min(rows):
    n = lcm(*(d for a, d in rows))
    assert len({d for a, d in rows}) == len(rows)
    cnt = bytearray(n); who = [0] * n
    for i, (a, d) in enumerate(rows):
        for x in range(a % d, n, d):
            cnt[x] = min(cnt[x] + 1, 2); who[x] = i
    assert all(cnt), 'hole'
    own = {who[x] for x in range(n) if cnt[x] == 1}
    assert own == set(range(len(rows))), 'a row without private point'
    return n

def lift(rows):
    n = lcm(*(d for a, d in rows))
    (a, _), = [(a, d) for a, d in rows if d == n]
    v = (n & -n).bit_length() - 1
    assert n >> v > 1
    return [(x, d) for x, d in rows if d != n] + [(a % 2 ** (v + 1), 2 ** (v + 1)), ((a + n) % (2 * n), 2 * n)]

W = {
 'ex11': [(0,2),(0,3),(1,8),(1,9),(11,12),(7,18),(5,24),(13,36),(31,72),(3,16),(139,144)],
 'core72b': [(0,2),(1,6),(1,8),(0,9),(11,12),(3,18),(5,24),(33,36),(15,72),(11,16),(51,144)],
}
for m in (3, 6, 12):
    W[f'core144_m{m}'] = [(0,2),(1,4),(3 % m,m),(5,9),(13,18),(35,36),(3,16),(7,24),(11,48),
                          (43,144),(47,72),(11,32),(91,288)]

for name, rows in W.items():
    core = tuple(sorted(d for a, d in rows[:9]))
    assert coverable_fast(core)
    cur = rows
    sizes = []
    for step in range(4):
        n = check_min(cur)
        assert set(core) <= {d for a, d in cur}
        sizes.append((len(cur), n))
        cur = lift(cur)
    print(name, 'core', core, 'MIN at (size, lcm):', sizes)
print('PASS')
