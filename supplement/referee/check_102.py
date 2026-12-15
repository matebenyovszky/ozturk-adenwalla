"""Independent checks for Astra's answer to Ozturk Problem 10.2 (Claude review).
Run: python -B check_102.py

Split move (as stated in ozturk_102.py): for e in D, u>=2, e_u = part of e on
primes dividing u, E = e/e_u, choose u distinct divisors h_1=1<...<h_u=E of E;
replace e by the moduli u*e_u*h_i.

1. The 8-set example: covering, private points, irreducibility by BRUTE FORCE
   (every 7-subset is non-coverable with any residues), the split, and the
   proper covering subset afterwards. Same for its delta images (sizes 9,10).
2. Exhaustive starting size <=7: enumerate ALL irreducible D (decided directly:
   coverable, and no (k-1)-subset coverable) with F(lcm)<=6 (Simpson), then EVERY
   e, u, and label set h (including gcd(u,N/e)=1, i.e. not using Astra's part 2),
   keep splits whose resulting moduli are pairwise distinct, and decide
   irreducibility of the result directly.
3. Part 2 test: every split with gcd(u,N/e)=1 found above must preserve IRR.
"""
import time
from itertools import combinations
from math import lcm, gcd
from common import F, covers_with, is_min_cover, coverable, divisors_gt1, simpson_certificate


STATS = {"cert": 0, "brute": 0}


def irreducible(D, allow_cert=False):
    D = tuple(sorted(D))
    if not coverable(D):
        return False
    if allow_cert and simpson_certificate(D):
        STATS["cert"] += 1
        return True
    STATS["brute"] += 1
    return not any(coverable(E) for E in combinations(D, len(D) - 1))


def split_moduli(e, u, h):
    E = e
    while gcd(E, u) > 1:
        E //= gcd(E, u)
    eu = e // E
    return E, [u * eu * x for x in h]


def splits(D):
    """yield (e,u,h,newset) for all split moves with distinct resulting moduli"""
    for e in D:
        for u in range(2, 64):
            E = e
            while gcd(E, u) > 1:
                E //= gcd(E, u)
            dE = [d for d in range(1, E + 1) if E % d == 0]
            if len(dE) < u:
                if u > len(divisors_gt1(e)) + 2:
                    break
                continue
            if E == 1:
                continue
            mids = [d for d in dE if 1 < d < E]
            for Z in combinations(mids, u - 2):
                h = (1,) + Z + (E,)
                _, M = split_moduli(e, u, h)
                rest = [m for m in D if m != e]
                new = rest + M
                if len(set(new)) == len(new):
                    yield e, u, h, tuple(sorted(new))


def example():
    rows = [(0, 2), (0, 3), (1, 6), (1, 8), (2, 9), (11, 12), (5, 18), (53, 72)]
    holes, priv = covers_with(rows)
    assert not holes and all(priv)
    for x, i in zip([4, 3, 7, 17, 29, 35, 5, 53], range(8)):
        assert x in priv[i]
    D = tuple(m for a, m in rows)
    assert irreducible(D)
    E, M = split_moduli(18, 2, (1, 9))
    assert M == [4, 36]
    # residues a + e*b_i mod new modulus, b=(0,1)
    new_rows = [r for r in rows if r[1] != 18] + [((5 + 18 * 0) % 4, 4), ((5 + 18 * 1) % 36, 36)]
    assert not covers_with(new_rows)[0]
    sub = [(0, 2), (0, 3), (1, 4), (1, 6), (11, 12)]
    assert not covers_with(sub)[0] and set(sub) <= set(new_rows)
    newD = tuple(sorted(m for a, m in new_rows))
    assert not irreducible(newD)
    print("example: D=%s irreducible (brute force); split e=18,u=2,h=(1,9) gives %s, reducible" % (D, newD))
    # delta images
    for j in (1, 2):
        Dj = D
        for _ in range(j):
            Dj = (2,) + tuple(2 * m for m in Dj)
        assert irreducible(Dj)
        new = [m for m in Dj if m != 18 * 2 ** j]
        E, M = split_moduli(18 * 2 ** j, 2, (1, 9))
        new = tuple(sorted(new + M))
        assert len(set(new)) == len(new) and not irreducible(new)
        print("  delta^%d: size %d irreducible -> split reducible" % (j, len(Dj)))


def small():
    t0 = time.time()
    irr = []
    for n in range(2, 2 ** 6 + 2):
        if F(n) > 6:
            continue
        dv = divisors_gt1(n)
        for k in range(1, 8):
            for D in combinations(dv, k):
                if lcm(*D) == n and irreducible(D):
                    irr.append(D)
    print("irreducible sets of size <=7: %d (%.0fs)" % (len(irr), time.time() - t0))
    by_k = {}
    for D in irr:
        by_k[len(D)] = by_k.get(len(D), 0) + 1
    print("  by size", dict(sorted(by_k.items())))
    moves = bad = coprime_moves = 0
    for D in irr:
        N = lcm(*D)
        for e, u, h, new in splits(D):
            moves += 1
            ok = irreducible(new, allow_cert=True)
            if gcd(u, N // e) == 1:
                coprime_moves += 1
                assert ok, ("part 2 fails", D, e, u, h)
            if not ok:
                bad += 1
                print("  COUNTEREXAMPLE", D, e, u, h, new)
    print("split moves with distinct moduli: %d (gcd(u,N/e)=1: %d); non-irreducible results: %d (%.0fs)"
          % (moves, coprime_moves, bad, time.time() - t0))
    print("  irreducibility of split results decided by Simpson certificate: %d, by brute force: %d" % (STATS["cert"], STATS["brute"]))
    assert bad == 0
    # cross-validate the certificate against brute force on small cases
    agree = 0
    for D in irr:
        for e, u, h, new in list(splits(D))[:3]:
            if len(new) <= 9 and simpson_certificate(new):
                assert not any(coverable(E) for E in combinations(new, len(new) - 1))
                agree += 1
    print("  certificate cross-checked by brute force on %d small split results" % agree)
    # Astra's three filtered candidates must not be irreducible
    for D in [(2, 3, 4, 6, 12, 16, 48), (2, 3, 6, 8, 16, 24, 48), (3, 4, 8, 12, 16, 24, 48)]:
        assert not irreducible(D)
    print("Astra's three N=48 candidates confirmed not irreducible")


if __name__ == "__main__":
    example()
    small()
    print("PASS")
