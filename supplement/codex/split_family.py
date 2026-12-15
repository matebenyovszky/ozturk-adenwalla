"""Private checks for Proof.md. Pure Python 3.10+, no third-party packages."""
from math import gcd, lcm, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def nextprime(k):
    while not prime(k+1):
        k += 1
    return k+1


def vp(x, p):
    j = 0
    while x % p == 0:
        j += 1
        x //= p
    return j


def part(x, u):
    y = 1
    while (d := gcd(x, u)) > 1:
        y *= d
        x //= d
    return y


class Digits:
    def __init__(self):
        self.rows = []
        self.N = 1
        self.finished = False
        self.cost = 0

    def step(self, p, ordinary, final=None):
        assert not self.finished and prime(p) and len(ordinary) == p-1
        labels = list(ordinary)
        if final is not None:
            labels.append(final)
            self.finished = True
        assert len(set(labels)) == len(labels)
        v = p**vp(self.N, p)
        if self.finished:
            assert lcm(*labels)*v == self.N
        for t, d in enumerate(labels, 1):
            assert d > 0 and self.N % d == 0 and gcd(p, d) == 1
            mod = p*v*d
            a = (t*v*pow(d, -1, p*v) % (p*v))*d
            assert a % d == 0 and a % (p*v) == t % p*v
            assert self.N % mod and (p*self.N) % mod == 0
            self.rows.append((a, mod))
        self.N *= p
        self.cost += p-1

    def split(self, e, u, H, b):
        assert self.finished and len(self.rows) == 1+self.cost
        old = {d:a for a,d in self.rows}
        assert len(old) == len(self.rows) and lcm(*old) == self.N
        D = part(e, u)
        E = e//D
        assert len(set(H)) == len(H) == u and sorted(b) == list(range(u))
        assert H[0] == 1 and H[-1] == E and all(E % t == 0 for t in H)
        new = [((old[e]+e*i) % (u*D*t), u*D*t) for i,t in zip(b,H,strict=True)]
        assert all(m not in old for a,m in new)
        g = gcd(u, self.N//e)
        for (a,m),i in zip(new,b,strict=True):
            assert (old[e]+e*i-a) % m == (e*u) % m == 0
            assert m//gcd(m, self.N) == u//g
        return new


def scan(rows, N):
    hits = bytearray(N)
    for a,d in rows:
        assert N % d == 0 and 0 <= a < d
        hits[a::d] = b'\1'*(N//d)
    assert all(hits)


def sharp(k):
    s = 3+k%2
    n = (k-1-s)//2
    assert n >= 2
    x = Digits()
    x.step(2, [1])
    x.step(3, [1,2])
    x.step(2, [3])
    for j in range(3,s+1):
        x.step(2, [1])
    for j in range(2,n+1):
        x.step(3, [1,2], 2**s if j == n else None)
    a,e = x.rows[-2]
    assert len(x.rows) == k and e == 2*3**n and x.N == 2**s*3**n
    b0 = a//2 % 2
    new = x.split(e,2,[1,3**n],[b0,1-b0])
    assert new[0] == (0,4)
    retained = x.rows[:4] + new[:1]
    assert {d for a,d in retained} == {2,3,4,6,12}
    scan(retained,12)
    if x.N <= 2_000_000:
        scan(x.rows,x.N)
        scan([r for r in x.rows if r[1] != e]+new,x.N)
        for a,d in x.rows:
            assert any(all(t % m != b for b,m in x.rows if m != d)
                       for t in range(a,x.N,d))
        return 1
    return 0


def fixed(u,w,offset):
    g = gcd(u,w)
    assert g > 1
    q = nextprime(max(u,w,2))
    r = nextprime(q)
    K = r+2*u+2
    primes = [p for p in range(2,q+1) if prime(p)]
    L = lcm(*range(1,q+1))
    base = K*sum((p-1)*vp(L,p) for p in primes)
    k = base+r+offset
    n,a = divmod(k-1-base,r-1)
    h = L**K * 2**a
    T = part(h,u)
    A = h//T
    D = T//part(w,u)
    B = h//(w*D)
    assert h == w*D*B and B % q**K == 0
    x = Digits()
    for p in primes:
        for j in range(vp(L if u%p == 0 else h,p)):
            x.step(p,range(1,p))
    for p in primes:
        if u%p == 0:
            for j in range(vp(h,p)-vp(L,p)):
                x.step(p,[q**t for t in range(1,p)])
    assert x.N == h
    keep = x.rows.copy()
    labels = [T,A]+[q**j for j in range(r-3)]
    for j in range(n):
        x.step(r,labels,D*B if j == n-1 else None)
    a0,e = x.rows[-1]
    assert len(x.rows) == k and not a0 and x.N == w*e and D == part(e,u)
    H = [1]+[q**(u+i) for i in range(1,u-1)]+[e//D]
    new = x.split(e,u,H,range(u))
    picked = new[::g]
    assert len(picked) == u//g
    assert len(keep)+len(picked) <= base+r-2+u//g < k+u-1
    assert all(h*u % d == 0 for a0,d in picked)
    # Exhaust every z on hZ modulo the common period u*h of retained rows.
    for z in range(u):
        hits = [i for i in range(0,u,g) if (h*z-new[i][0]) % new[i][1] == 0]
        assert hits == [w*z*pow(r**n,-1,u) % u]
    return k


if __name__ == "__main__":
    scans = sum(sharp(k) for k in range(8,301))
    print("Five survivors, k=8..300. Full input/output period scans:",scans)
    pairs = [(u,w) for u in range(2,13) for w in range(2,17) if gcd(u,w)>1]
    sizes = [fixed(u,w,j) for u,w in pairs for j in (0,1,7,30,73)]
    print("Fixed pairs:",len(pairs),"instances:",len(sizes),"size range:",min(sizes),max(sizes))
    print("PASS")

