"""Independent finite scan of the threshold for Problem 10.4.
The reduction to F<=k-2 is mathematical and shared with ozturk_104.py.
Since p<=2^(p-1), every candidate period is at most 2^(k-2).
Enumerate all periods directly. Keep each residue class as a bit mask
and compute the union and the points with multiplicity >=2 separately.
At each step retain at least one exclusively covered point per row
when minimality is required. Pin only the first residue to zero by
translation. Before that first row, the period is arbitrary. No further
translation symmetry or support filters are used. A proper covering
subset may always be enlarged to a single deletion.
"""
from functools import lru_cache
from itertools import combinations
from math import lcm
if not __debug__:raise ValueError("assertions required")

def cost(n):
    v=0
    for p in range(2,n+1):
        while n%p==0:
            n//=p
            v+=p-1
    return v

@lru_cache(None)
def classes(n,d):
    return [sum(1<<j for j in range(a,n,d)) for a in range(d)]

@lru_cache(None)
def covered(D,minimal):
    n=lcm(*D)
    goal=(1<<n)-1
    reserve=[sum(n//d for d in D[j:]) for j in range(len(D)+1)]
    def prove(j,u,bad,chosen):
        if j==len(D):return u==goal
        if n-u.bit_count()>reserve[j]:return False
        for z in classes(n,D[j])[:1 if not j else D[j]]:
            overlap=bad|(z&u)
            if minimal and (z&u==z or any(x&overlap==x for x in chosen)):continue
            if prove(j+1,u|z,overlap,chosen+(z,)):return True
        return False
    return prove(0,0,0,())

def test():
    total=0
    for k in range(2,11):
        yes=tried=0
        for n in range(2,2**(k-2)+1):
            if cost(n)>k-2:continue
            for D in combinations([i for i in range(2,n+1) if n%i==0],k):
                if lcm(*D)!=n:continue
                tried+=1
                if not covered(D,True):continue
                yes+=1
                for E in combinations(D,k-1):
                    assert not covered(E,False)
        print(k,tried,yes,flush=True)
        assert yes=={9:2,10:28}.get(k,0)
        total+=yes
    assert total==30
    print('PASS')
if __name__=='__main__':test()
