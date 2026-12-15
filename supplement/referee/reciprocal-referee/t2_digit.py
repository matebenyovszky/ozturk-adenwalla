"""Test 2: Codex's quantitative construction, claim (b), and the README section-3 padding.

N_x = lcm(1..x).  Process primes increasingly, each with all its powers p^j <= x; at level p^j
use the rows p^j t (1 <= t < p) with residue t p^(j-1) mod p^j t; finish with the zero row
modulo the full period.  Padding: before the final row add binary levels 2^(a+1), 2^(a+2), ...
(sole modulus = the new full power of two, residue 2^(j-1) mod 2^j), final modulus = new period.

Checks per instance:
  1. moduli distinct; the prescribed residues cover Z (sieve), and miss exactly 0 before the
     final row;
  2. IRR by brute force (cover.py: every one-deletion non-coverable with ARBITRARY residues);
  3. IRR independently via the Simpson obstruction: every proper subset T has |T| <= F(lcm T)
     (Simpson/Jenkin: a minimal cover with lcm L has >= F(L)+1 classes);
  4. |M| = 1 + F(N_final) (equality class d = 0).
Negative controls: (i) a row with label t = p (not allowed) replacing the final row;
(ii) the final row replaced by a proper divisor of N that is not a label.
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import lcm, log
from functools import reduce
from fractions import Fraction as Fr
from cover import coverable, irreducible, check_cover, F, S, ENGINE


def primes_upto(x):
    return [p for p in range(2, x + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]


def construct(x, pad=0):
    rows = {}
    period = 1
    for p in primes_upto(x):
        q = p
        while q <= x:
            for t in range(1, p):
                m = q * t
                assert m not in rows
                assert period % (q // p * t) == 0  # label and lower digits already processed
                rows[m] = (q // p) * t % m
            period *= p
            q *= p
    assert period == reduce(lcm, range(1, x + 1))
    for _ in range(pad):
        a = 0
        while period % 2 ** (a + 1) == 0:
            a += 1
        m = 2 ** (a + 1)
        assert m not in rows
        rows[m] = 2 ** a
        period *= 2
    assert period not in rows
    pre = dict(rows)
    rows[period] = 0
    return rows, pre, period


def missed(assign, L):
    return [y for y in range(L) if not any(y % m == r for m, r in assign.items())]


def simpson_obstruction(M):
    M = sorted(M)
    n = len(M)
    for mask in range((1 << n) - 1):  # all proper subsets
        T = [M[i] for i in range(n) if mask >> i & 1]
        if T and len(T) > F(reduce(lcm, T)):
            return False, T
    return True, None


def main():
    t0 = time.time()
    cases = [(5, 0), (5, 1), (5, 2), (6, 0), (7, 0), (7, 1), (8, 0), (8, 1), (9, 0)]
    for x, pad in cases:
        rows, pre, N = construct(x, pad)
        M = sorted(rows)
        assert len(M) == len(set(M))
        assert check_cover(rows)
        assert missed(pre, N) == [0]
        k = len(M)
        assert k == 1 + F(N)
        so, bad = simpson_obstruction(M)
        brute = irreducible(M, budget=3000, use_milp=True)
        pure = irreducible(M, use_simpson=False, budget=3000, use_milp=True)
        print(f"x={x} pad={pad}: k={k} N={N} S={float(S(M)):.6f} sum_p H_(p-1)/p part ok; "
              f"Simpson-obstruction={so} IRR(solver+Simpson)={brute} IRR(no Simpson: DFS+MILP)={pure}  ({time.time()-t0:.1f}s)")
        assert so and brute and pure
    # value of the construction vs Ozturk's Table 1 (must not exceed S_max)
    tab = {9: Fr(17, 10), 15: Fr(2243, 1080), 16: Fr(907, 420), 18: Fr(2921, 1260), 10: Fr(109, 60)}
    for x, pad in [(5, 0), (5, 1), (7, 0), (8, 0), (9, 0)]:
        rows, _, N = construct(x, pad)
        k = len(rows)
        print(f"  k={k}: construction S={S(rows)} <= S_max(k)={tab[k]}", S(rows) <= tab[k])
        assert S(rows) <= tab[k]
    # negative controls
    rows, pre, N = construct(5)
    bad1 = sorted(set(pre) | {25})            # label t = p = 5 at level 5: modulus 25 does not divide N
    print("neg (i) replace final row 60 by 25:", "coverable" if coverable(bad1) else "NOT coverable")
    assert not coverable(bad1)
    bad2 = sorted(set(pre) | {12})            # 12 = 4*3 divides 60, is not a label, and is fresh
    r2 = irreducible(bad2)
    print("neg (ii) final row 12 (proper divisor of N):", "IRR" if r2 else "not IRR")
    assert r2 is False
    rows7, pre7, N7 = construct(7)
    bad3 = sorted((set(rows7) - {14}) | {49})  # drop a label, add a non-dividing fresh modulus
    print("neg (iii) x=7 with label 14 replaced by 49:", "coverable" if coverable(bad3) else "NOT coverable")
    assert not coverable(bad3)

    # counting / asymptotics of k(x) and the first-power sum, for the record
    from math import isqrt
    def sieve(n):
        b = bytearray([1]) * (n + 1); b[0] = b[1] = 0
        for i in range(2, isqrt(n) + 1):
            if b[i]: b[i * i::i] = bytearray(len(b[i * i::i]))
        return [i for i in range(n + 1) if b[i]]
    g = 0.5772156649015329
    for X in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        P = sieve(X)
        kx = 1 + sum((p - 1) * int(round(log(X) // log(p))) if p * p <= X else p - 1 for p in P)
        # exact count of powers: number of j>=1 with p^j <= X
        kx = 1
        for p in P:
            q = p
            while q <= X:
                kx += p - 1
                q *= p
        H = 0.0; h = [0.0] * (X + 1)
        for i in range(1, X + 1):
            H += 1 / i; h[i] = H
        first = sum(h[p - 1] / p for p in P)
        lk = log(kx)
        print(f"X={X}: k(x)={kx}, k/(x^2/(2 log x))={kx/(X*X/(2*log(X))):.4f}, "
              f"sum H_(p-1)/p - (log x + g loglog x) = {first - log(X) - g*log(log(X)):.4f}, "
              f"first - (0.5 log k + (g+0.5) loglog k) = {first - 0.5*lk - (g+.5)*log(lk):.4f}")
    print("decision engines used:", ENGINE)
    print(f"PASS ({time.time()-t0:.1f}s)")


if __name__ == "__main__":
    main()
