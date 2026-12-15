"""Independent joint spectrum replay through k=10.
Run python -B -W error audit_binary.py beside spectrum.py and audit_spectrum.py.
Uses prefix-tree symmetries from audit_spectrum.py. These preserve
the unordered pair of possible binary split assignments: both output
rows choose opposite children of the binary node tested by the old
row, and the large row keeps the old odd-prime coordinates. A tree
permutation may exchange the roles of the children. Both choices
are therefore tested. For each normalized assignment keep bit masks
of the union and the points hit twice. On the split output retain
all rows forced by private points, then solve the residual finite
cover by branching on an uncovered point. The reassigned optimum
is the first matching MIN subset in the small catalog.
"""
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm
from audit_spectrum import test,budget,layers
if not __debug__:raise RuntimeError('Assertions required')
def catalog(k):
    for n in range(2,2**(k-1)+1):
        if budget(n)>=k:continue
        for D in combinations([d for d in range(2,n+1) if n%d==0],k):
            if lcm(*D)==n and test(D):yield D

def choices(D):
    n=lcm(*D)
    goal=(1<<n)-1
    reserve=[sum(n//d for d in D[i:]) for i in range(len(D)+1)]
    def walk(i,U,V,used,res):
        if i==len(D):
            if U==goal:yield res
            return
        if n-U.bit_count()>reserve[i]:return
        d=D[i]
        seen=set()
        for a,row in enumerate(layers(n,d)):
            if row&U==row:continue
            bad=V|(U&row)
            if any(y&bad==y for y in used):continue
            code=tuple(gcd(a-b,gcd(d,m)) for b,m in zip(res,D))
            if code in seen:continue
            seen.add(code)
            yield from walk(i+1,U|row,bad,used+(row,),res+(a,))
    return walk(0,0,0,(),())

def displayed(R):
    n=lcm(*R)
    alive=(1<<n)-1
    masks=[]
    U=V=0
    for d,a in R.items():
        row=layers(n,d)[a]
        V|=U&row
        U|=row
        masks.append(row)
    assert U==alive
    forced=0
    for row in masks:
        if row&~V:
            alive&=~row
            forced+=1
    @lru_cache(None)
    def minimum(holes):
        if not holes:return 0
        bit=holes&-holes
        return 1+min(minimum(holes&~row) for row in masks if bit&row)
    return forced+minimum(alive)

EXPECTED={5:{(6,6)},6:{(7,7)},7:{(8,8)},
8:{(5,5),(5,8),(6,6),(6,7),(7,7),(7,8),(9,9)},
9:{(5,5),(5,9),(6,6),(6,9),(7,7),(7,8),(7,9),(8,8),(8,9),(9,9),(10,10)},
10:{(5,5),(5,10),(6,6),(6,7),(6,8),(6,9),(6,10),(7,7),(7,8),(7,10),
    (8,8),(8,9),(8,10),(9,9),(9,10),(10,10),(11,11)}}
def audit():
    catalog_masks={}
    for k in range(5,11):
        good=list(catalog(k))
        for D in good:catalog_masks[sum(1<<d for d in D)]=k
        pairs=set()
        total=0
        for D in good:
            for e in D:
                odd=e
                while odd%2==0:odd//=2
                if odd==1:continue
                small=2*e//odd
                X=(set(D)-{e})|{small,2*e}
                if len(X)!=k+1:continue
                mask=sum(1<<d for d in X)
                r=next((v for y,v in catalog_masks.items() if y&mask==y),k+1)
                if r==k+1:pairs.add((r,r));continue
                total+=1
                for a in choices(D):
                    R=dict(zip(D,a))
                    old=R.pop(e)
                    for x in (old,old+e):
                        R[small]=x%small
                        R[2*e]=(x+e)%(2*e)
                        s=displayed(R)
                        pairs.add((r,s))
        print(k,len(good),total,sorted(pairs),flush=True)
        assert pairs==EXPECTED[k]

if __name__=='__main__':
    audit()
    print('PASS')

