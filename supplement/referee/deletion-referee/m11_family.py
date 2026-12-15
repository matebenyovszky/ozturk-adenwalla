"""MIN-subset families of M11 and its split descendants, computed directly (no block lemma).

For each (t, s) build D(t, s) by t ternary splits of the 72-descendant (u=3, h=1,2,8) and
s binary splits of the 144-descendant (u=2, h=1,9); then enumerate ALL MIN subsets with the
point-driven test (filters: density, Jenkin-Simpson, top-power; for M11 also unfiltered), and
compare with the family predicted by the block lemma. Report eta = least proper deletion size.
"""
import sys, time
from math import gcd, lcm
from covlib import min_family, is_min_pt, is_min_row, min_assignment_pt, verify_min_assignment


def upart(e, u):
    eu = 1
    for p in range(2, u + 1):
        if u % p == 0 and all(p % q for q in range(2, p)):
            while e % p == 0:
                e //= p
                eu *= p
    return eu


def split_block(e, u, hs):
    eu = upart(e, u)
    E = e // eu
    assert all(E % h == 0 for h in hs) and len(set(hs)) == u and E in hs
    return [u * eu * h for h in hs]


def build(t, s):
    C = [2, 3, 8, 9, 12, 18, 24, 36]
    D = set(C + [16, 72, 144])
    b72, b144 = {72}, {144}
    e = 72
    for j in range(t):
        N = lcm(*D)
        assert gcd(3, N // e) == 1, (t, s, j)
        B = split_block(e, 3, (1, 2, 8))
        assert not (set(B) & D)
        D = (D - {e}) | set(B); b72 = (b72 - {e}) | set(B); e = max(B)
    e = 144
    for j in range(s):
        N = lcm(*D)
        assert gcd(2, N // e) == 1, (t, s, j)
        B = split_block(e, 2, (1, 9))
        assert not (set(B) & D)
        D = (D - {e}) | set(B); b144 = (b144 - {e}) | set(B); e = max(B)
    return tuple(sorted(D)), frozenset(C), frozenset(b72), frozenset(b144)


if __name__ == '__main__':
    cases = [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (0, 3), (2, 0), (1, 2)]
    if len(sys.argv) > 1:
        cases = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
    for t, s in cases:
        t0 = time.time()
        D, C, b72, b144 = build(t, s)
        fam = set(min_family(D))
        full = frozenset(D)
        predicted = {full, C | b72, C | {16} | b144}
        proper = sorted((sorted(full - T) for T in fam if T != full), key=len)
        eta = min(len(full - T) for T in fam if T != full)
        singles = [m for m in D if (full - {m}) in fam]
        # each single deletion also re-checked with the row-ordered method
        singles_row = [m for m in D if is_min_row(tuple(sorted(full - {m})))]
        print(f'(t,s)=({t},{s}) k={len(D)} lcm={lcm(*D)} D={list(D)}')
        print(f'  #MIN subsets={len(fam)} matches lemma prediction: {fam == predicted}')
        print(f'  proper MIN subsets omit: {proper}')
        print(f'  eta={eta} predicted min(2+s,1+2t)={min(2 + s, 1 + 2 * t)}'
              f'  successful single deletions: pt={singles} row={singles_row}'
              f'  seconds={time.time() - t0:.1f}', flush=True)
        assert fam == predicted and eta == min(2 + s, 1 + 2 * t) and singles == singles_row
        if (t, s) == (0, 0):
            # unfiltered recheck on all 2047 subsets of M11 (density filter only)
            from itertools import combinations
            good = set()
            for r in range(1, 12):
                for T in combinations(D, r):
                    L = lcm(*T)
                    if sum(L // m for m in T) >= L and is_min_pt(T):
                        good.add(frozenset(T))
            print('  unfiltered M11 recheck:', good == fam, flush=True)
            assert good == fam
        a = min_assignment_pt(D)
        assert verify_min_assignment(a)
        print('  MIN certificate (m:a):', sorted(a.items()), flush=True)
    print('PASS')
