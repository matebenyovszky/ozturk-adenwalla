"""Second finite scan for spectrum.py. Python 3.10+ standard library.
Run python -B -W error audit_spectrum.py. The mathematical period bound
and the list of expected witnesses are shared. This search instead
enumerates periods directly (p<=2^(p-1) implies N<=2^F(N)), stores
the union and points hit twice, and prunes via independent digit-tree
symmetries. For d and fixed earlier rows (b,m), two residues a with
the same entire vector gcd(a-b,gcd(d,m)) are interchangeable.
Indeed, on each prime axis the vector records common prefix lengths
with every earlier row in base p. A permutation of children fixing
paths to every earlier tested prefix maps one candidate to the other.
At the first digit where they differ no earlier longer path can pass
through either of their two child nodes, by equality of the lengths.
Use this tree permutation on the whole axis, including subsequent
rows. Earlier rows are fixed as sets and future rows stay residue
classes of their original moduli. Take products by CRT.

For k=11 enumerate the possible thinned proper subset S first.
It is MIN of size 9 or 10 and admits a private assignment with
a hole. If |S|=10 then N=lcm S. If |S|=9 then N/(lcm S) is 1 or 2.
In each case add all possible distinct divisors of N and test MIN.
The universal Hall reduction and extension lemma are in spectrum.py.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm
from spectrum import cores
if not __debug__:raise RuntimeError('Assertions required')
def budget(n):
    total=0
    for p in range(2,n+1):
        while n%p==0:
            n//=p
            total+=p-1
    assert n==1
    return total

@lru_cache(None)
def layers(n,d):
    return [sum(1<<j for j in range(a,n,d)) for a in range(d)]

@lru_cache(None)
def test(D,holes=False,private=True):
    n=lcm(*D)
    goal=(1<<n)-1
    reserve=[sum(n//d for d in D[i:]) for i in range(len(D)+1)]
    def walk(i,U,V,used,res):
        if i==len(D):return (U!=goal)==holes
        if not holes and n-U.bit_count()>reserve[i]:return False
        if holes and U==goal:return False
        d=D[i]
        seen=set()
        for a,row in enumerate(layers(n,d)):
            if private and row&U==row:continue
            bad=V|(U&row)
            if private and any(y&bad==y for y in used):continue
            code=tuple(gcd(a-b,gcd(d,m)) for b,m in zip(res,D))
            if code in seen:continue
            seen.add(code)
            if walk(i+1,U|row,bad,used+(row,),res+(a,)):return True
        return False
    return walk(0,0,0,(),())

def get(k):
    tried=good=0
    exc=set()
    for N in range(2,2**(k-1)+1):
        if budget(N)>=k:continue
        div=[d for d in range(2,N+1) if N%d==0]
        if k==10 and len(div)<11:continue
        for D in combinations(div,k):
            if lcm(*D)!=N:continue
            tried+=1
            if not test(D):continue
            good+=1
            if test(D,True):exc.add(D)
    print(k,tried,good,len(exc),flush=True)
    return exc

def extend(S,t):
    choices=set()
    for f in range(1,2**(t-1)+1):
        N=f*lcm(*S)
        for T in combinations([d for d in range(2,N+1) if N%d==0 and d not in S],t):
            A=tuple(sorted(S+T))
            if test(A):choices.add(A)
    return choices

def check():
    for k in range(1,9):assert not get(k)
    nine=get(9)
    assert nine==set(cores())
    reached=set()
    for S in nine:
        assert not extend(S,1)
        reached.update(extend(S,2))
        if lcm(*S)==144:assert not extend(S,3)
    print('k=11 containing a core of size 9',len(reached),flush=True)
    assert reached=={tuple(sorted(S+T)) for S in nine if lcm(*S)==72
              for T in combinations((16,48,144),2)}
    ten=get(10)
    lifted=set()
    for S in ten:lifted.update(extend(S,1))
    assert lifted<=reached
    print('k=11 containing a core of size 10',len(lifted),flush=True)
    D=(2,3,5,8,10,12,15,20,24,30,40,120)
    assert test(D) and test(D[:-1])
    for S in combinations(D,10):assert not test(S,False,False)
    print('k=12 double deletions 66')
    print('PASS')
if __name__=='__main__':check()

