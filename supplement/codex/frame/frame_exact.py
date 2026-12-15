"""Exact, sufficient irreducibility check for the four examples in Proposition 24.
Python 3.12 stdlib. No MILP. No import from other proof or referee programs.
The only theorem invoked is the Jenkin--Simpson bound using the exact lcm.
"""
from math import lcm

def factors(n):
    p = 2
    while p * p <= n:
        while n % p == 0:
            yield p
            n //= p
        p += 1
    if n > 1:
        yield n

def F(n):
    return sum(p - 1 for p in factors(n))

def audit(x):
    N = lcm(*range(1,x+1))
    rows = [(N,0)]
    for q in range(2,x+1):
        primes = set(factors(q))
        if len(primes) == 1:
            p, = primes
            rows.extend((q*t,(q//p)*t) for t in range(1,p))
    mods = {m for m,_ in rows}
    assert len(mods) == len(rows) == F(N)+1
    assert all(N % m == 0 for m in mods)
    covered = {v for m,a in rows[1:] for v in range(a,N,m)}
    assert set(range(N))-covered == {0}
    # Every proper subfamily S has exact lcm d dividing N, and
    # |S| <= min(len(mods)-1, number of moduli dividing d).
    # If some proper subfamily covers after reassignment, so does a
    # minimal one S, and then |S| >= 1 + F(d), a contradiction.
    divs = [d for d in range(1,N+1) if N%d==0]
    for d in divs:
        upper = min(len(mods)-1,sum(d%m==0 for m in mods))
        if upper > F(d):
            raise ValueError((x,d,upper,F(d)))
    print(f"x={x} period={N} size={len(rows)} divisors={len(divs)} IRR")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for x in (5,7,8,9):
        audit(x)
    print("PASS")

