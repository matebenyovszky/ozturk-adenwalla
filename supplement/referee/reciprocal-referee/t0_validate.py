"""Test 0: validate the IRR decision procedure against published counts.

I(k) = number of irreducible covering sets of size k.  Published values (exhaustive searches
by others, quoted in teorth/erdosproblems issue #509 and consistent with Ozturk's Table 1):
I(5..9) = 1, 4, 15, 65, 318.  By Simpson, lcm M has F(lcm M) <= k-1, so every IRR k-set is a
k-subset of the divisors of some N with F(N) = k-1 (multiply by 2 to raise F).  We classify all
subsets of Div(N) minus {1} for those N and count the distinct IRR k-sets.  Also: S_max(k) for
k <= 9 must equal Ozturk's Table 1.
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from cover import classify_subsets_parallel, divisors, F, S, ENGINE

PUBLISHED = {5: 1, 6: 4, 7: 15, 8: 65, 9: 318}
SMAX = {5: Fr(4, 3), 6: Fr(17, 12), 7: Fr(35, 24), 8: Fr(14, 9), 9: Fr(17, 10)}


def Ns_with_F(f):
    primes = [p for p in range(2, f + 2) if all(p % q for q in range(2, p))]
    out = []

    def rec(i, rem, N):
        if i == len(primes):
            if rem == 0:
                out.append(N)
            return
        p = primes[i]
        e = 0
        while e * (p - 1) <= rem:
            rec(i + 1, rem - e * (p - 1), N * p ** e)
            e += 1
    rec(0, f, 1)
    return out


def main():
    t0 = time.time()
    cache = {}
    for k in sorted(PUBLISHED):
        found = set()
        for N in Ns_with_F(k - 1):
            if N not in cache:
                D = [d for d in divisors(N) if d > 1]
                st, irr, und = classify_subsets_parallel(D)
                assert und == 0
                cache[N] = [tuple(D[i] for i in range(len(D)) if m >> i & 1) for m in irr]
            found.update(M for M in cache[N] if len(M) == k)
        smax = max(S(M) for M in found)
        print(f"k={k}: I(k)={len(found)} (published {PUBLISHED[k]}), S_max={smax} (Ozturk {SMAX[k]})"
              f"  [{time.time()-t0:.1f}s]")
        assert len(found) == PUBLISHED[k] and smax == SMAX[k]
    print("decision engines used:", ENGINE)
    print("PASS")


if __name__ == "__main__":
    main()
