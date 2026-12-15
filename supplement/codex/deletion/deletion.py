"""Minimum size for failure of single deletion, Python 3.12, standard library.
Run python -B -W error deletion.py. All indices are moduli, not assigned rows.
Method 1 enumerates possible small cores then periods of extensions.
Method 2 enumerates candidate periods up front and uses digit permutations.
Both need the article's finite bound F(lcm) <= k-1 and heights inequality.
"""
from functools import cache
from itertools import combinations as choose, product
from math import gcd,lcm,prod
if not __debug__: raise RuntimeError("Enable assertions")

def divisors(n):return [m for m in range(2,n+1) if not n%m]
def weight(n):
    w=0
    for p in range(2,n+1):
        while n%p==0:
            w+=p-1
            n//=p
        if n==1: break
    return w

@cache
def translation(D,hole=False):
    """Preserve old residues by translating by multiples of the current lcm."""
    n=lcm(*D)
    full=(1<<n)-1
    choices=[]
    period=1
    for m in D:
        step=full//((1<<m)-1)
        choices.append([step<<j for j in range(gcd(period,m))])
        period=lcm(period,m)
    capacity=[sum(n//d for d in D[i:]) for i in range(len(D)+1)]
    def walk(i,U,priv):
        if i==len(D):return bool(U)==hole
        if U.bit_count()<len(D)-i+int(hole):return False
        if not hole and U.bit_count()>capacity[i]:return False
        for row in choices[i]:
            if not row&U:continue
            survivors=[v&~row for v in priv]
            if all(survivors) and walk(i+1,U&~row,survivors+[U&row]):return True
        return False
    return walk(0,full,[])

@cache
def tree(D,hole=False):
    """Match with a second implementation using CRT digit symmetries.
    The vector of common prefix lengths with the previous residues, on all
    axes, is encoded by gcds. Equal vectors are interchangeable by digit-tree
    permutations fixing all previously assigned classes as sets.
    """
    n=lcm(*D)
    full=(1<<n)-1
    masks=[[sum(1<<j for j in range(a,n,m)) for a in range(m)] for m in D]
    def walk(i,union,multiple,used,labels):
        if i==len(D):return (union!=full)==hole
        if hole and union==full:return False
        if not hole and n-union.bit_count()>sum(n//m for m in D[i:]):return False
        seen=set()
        for a,row in enumerate(masks[i]):
            if row|union==union:continue
            bad=multiple|(row&union)
            if any(not (v&~bad) for v in used):continue
            pattern=tuple(gcd(a-b,gcd(D[i],m)) for b,m in zip(labels,D))
            if pattern in seen:continue
            seen.add(pattern)
            if walk(i+1,union|row,bad,used+[row],labels+[a]):return True
        return False
    return walk(0,0,0,[],[])

core=(2,3,8,9,12,18,24,36,72)
seed=tuple(sorted(core+(16,144)))
def projection_test(decide):
    # Check every one of the 2048 subsets, rejecting by the density bound first.
    good=set()
    for r in range(1,len(seed)+1):
        for D in choose(seed,r):
            if sum(144//m for m in D)>=144 and decide(D):good.add(D)
    assert good=={seed,core,tuple(x for x in seed if x!=72)}
    print(decide.__name__,'seed MIN subsets',sorted(good),flush=True)

def first():
    """Enumerate core periods via prime exponent vectors."""
    C=set()
    for j in range(1,11):
        for a in product(range(j),range((j-1)//2+1),range((j-1)//4+1),range((j-1)//6+1)):
            if sum((p-1)*e for p,e in zip((2,3,5,7),a))>=j:continue
            n=prod(p**e for e,p in zip(a,(2,3,5,7)))
            for D in choose(divisors(n),j):
                if lcm(*D)!=n:continue
                if translation(D) and translation(D,True): C.add(D)
    return C

def second():
    """Enumerate periods directly. Discard if a top digit occurs too rarely."""
    C=set()
    for n in range(2,513):
        d=divisors(n)
        w=weight(n)
        if w>=10:continue
        primes=[p for p in d if len(divisors(p))==1]
        tops=[(p,max(q for q in d if all(q%r for r in primes if r!=p))) for p in primes]
        for j in range(w+1,min(10,len(d))+1):
            for D in choose(d,j):
                if any(sum(m%q==0 for m in D)<p for p,q in tops):continue
                if tree(D) and tree(D,True):C.add(D)
    return C

def extend(C,k,decide):
    found=set()
    for S in sorted(C):
        t=k-len(S)
        if t<2:continue
        L=lcm(*S)
        # Once the absence of cores through size eight is checked, t<=3.
        factors=range(1,2**(t-1)+1) if decide is translation else range(1,1+{2:2,3:4}[t])
        for q in factors:
            if decide is translation and weight(q)>t-1:continue
            n=q*L
            for extra in choose([m for m in divisors(n) if m not in S],t):
                D=tuple(sorted(S+extra))
                if lcm(*D)!=n:continue
                if decide(D):found.add(D)
    out={}
    for D in sorted(found):
        out[D]=tuple(m for i,m in enumerate(D) if decide(D[:i]+D[i+1:]))
        assert out[D],D
    print(decide.__name__,k,'distinct sets tested for single deletion',len(found),
          'minimum number of successful deletions',min(map(len,out.values())),flush=True)
    return out

if __name__=='__main__':
    for decide in (translation,tree):projection_test(decide)
    a=first()
    print('cores by size',[(j,sum(len(S)==j for S in a)) for j in range(1,11)],flush=True)
    assert min(map(len,a))==9
    b=second()
    assert a==b
    for k in (11,12):
        A=extend(a,k,translation)
        B=extend(b,k,tree)
        assert A==B
    print('PASS')

