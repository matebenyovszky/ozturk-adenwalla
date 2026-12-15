"""Exact reassignment spectrum and all smallest proper covering subsets.
Private verification, @matebenyovszky with Codex assistance. 2026-12-13.
Run python -B -W error spectrum.py. No external dependencies.
Reference: Ege Ozturk, Problem 10.4, doi:10.13140/RG.2.2.16138.63684.
No assertion of priority. See also audit_spectrum.py for a second scan.

A MIN set consists of distinct integer moduli >1 admitting a cover of Z
with a private point for every row. Let rho be the least size of a
subset admitting a cover under arbitrary reassignment of residues.

THEOREM. Among MIN sets of size k the spectrum of rho is empty for k<5,
{k} for 5<=k<=10, {9,11} for k=11, and all integers 9 through k for
every k>=12. There are exactly six MIN sets of size 11 with rho<11.
Exactly five sets of nine moduli occur as covering proper subsets of
MIN sets of arbitrary larger size. Two (period 72) occur at every
size >=11 and three (period 144) at every size >=13, with no other
sizes possible for these proper inclusions. Their explicit lists are
the dictionary keys returned by cores() below.

1. Finite reductions. Put F(N)=sum_{p|N} v_p(N)(p-1).
Use the Chinese remainder coordinates of the period N=lcm D, each
prime-power axis expanded into base-p digits. Give each digit p-1
slots. Every nonempty digit set J is touched by more rows than its
total number of slots. Indeed otherwise take an inclusion-minimal
counterexample J. For any subfamily of the touching rows, let T be
the digits of J that the subfamily touches. When T=J there are
enough slots by assumption. When T is proper subtract the rows
touching J minus T, more numerous than the slots there, and disjoint
from the chosen subfamily. Thus Hall's criterion matches the rows
touching J to distinct slots in J that they test. Choose each digit
to avoid all rows matched there. At most p-1 values are forbidden.
The other rows then cover regardless of the digits in J, contrary to
minimality. This gives the Jenkin-Simpson bound k>=1+F(N) and at
least p rows divisible by each maximal power p^a||N.

If S is a proper covering subset, thin it to a minimal cover. With
L=lcm S and t=k-|S|, the digits above the heights in L have
F(N/L) slots touched by at most t rows. Hence F(N/L)<=t-1, also
true when N=L. In particular F(N)<=k-2 by applying the bound to S.
This last implication uses only the thinned S, and F(N/L)<=t-1
itself works without thinning. The assignment inherited by S from
the original MIN witness has private points and a hole, namely a
private point of some discarded row.

For every set of size <=9 satisfying the budget and top powers,
check whether it admits both a minimal cover and an assignment
with private points and a hole. There are none through eight, and
exactly the five listed sets at nine. Thus rho>=9 whenever rho<k.
A covering proper subset of size nine has to admit a minimal cover
since a smaller one is impossible. To classify all possible smaller
sizes for extending these five sets, use F(N/L)<=t-1. For t=1 the
only multiplier is 1, for t=2 it is 1 or 2, for t=3 it belongs
to {1,2,3,4}. Check all possible supersets for t=1 on the first
two and 1<=t<=3 on the last three. All are negative. This also
settles k=10. For k=11 separately scan F(N)<=9, checking MIN
and every single deletion for ordinary coverability. Exactly six
sets have a successful deletion, all containing a period-72 core.
This proves the exceptional gap at k=11.

2. Exact finite decisions. Test rows in increasing modulus order.
If the previous lcm is L, translation by multiples of L changes no
previous residue and acts transitively within each residue class
mod gcd(L,d) on the next modulus d, preserving all properties
when future residues are translated too. Test those representatives.
Bit masks store uncovered points modulo the total period, and in
private-point searches each row's surviving private points. Every
pending row will need a separate presently uncovered point. A hole
requires one more. Conversely if coverage is required, remaining row
sizes must sum to at least the number of uncovered points. No other
search restrictions are used on residues.

3. Realizations. All finite witnesses are verified pointwise.
An extension from each size to the next retaining a fixed core is
available if the MIN cover includes its period N and N has an odd
prime divisor. Replace a mod N by a mod 2^(v2(N)+1) and a+N mod 2N.
These moduli are fresh and distinct. The two lifts of a are private
for separate new rows. Every other old private point has a lift
avoiding the binary row, and neither lift meets the new period row.
The result is MIN with period 2N. In the five examples the period
row is outside the core and remains so. Thus all larger sizes are
realized without changing the nine core moduli.

For any MIN set D put delta(D)={2} union {2d: d in D}. Adding 0 mod
2 and mapping (a,d) to (2a+1,2d) gives a MIN witness. Furthermore
rho(delta(D))=1+rho(D). The upper bound follows by applying delta
to a smallest cover. In any covering subset containing 2 restrict
to the other parity, which requires at least rho(D) rows. Without
2 the two parities require disjoint groups each of size >=rho(D).
Use delta on a size-five MIN set to obtain rho=k for all k>=5.
For 9<=r<=k-2 apply delta r-9 times to a size k-(r-9) example with
rho=9. Finally a size-twelve example with rho=11 is checked below
by a covering on eleven and by excluding every double deletion.
Repeated delta gives rho=k-1 for every k>=12.
"""
from functools import lru_cache
from itertools import combinations,product
from math import gcd,lcm,prod
if not __debug__:raise RuntimeError('Assertions required')
P=(2,3,5,7)

def powers(budget):
    for A in product(*(range(1+budget//(p-1)) for p in P)):
        if sum((p-1)*a for p,a in zip(P,A))<=budget:
            yield prod(p**a for p,a in zip(P,A)),[(p,p**a) for p,a in zip(P,A) if a]

def divisors(N):
    return [d for d in range(2,N+1) if N%d==0]

def candidates(k,budget):
    assert budget<=9   # 11 would already cost 10
    for N,top in powers(budget):
        for D in combinations(divisors(N),k):
            if lcm(*D)==N and all(sum(d%q==0 for d in D)>=p for p,q in top):
                yield D

def search(D,hole=False,private=True):
    assert not hole or private
    N=lcm(*D)
    full=(1<<N)-1
    choices=[]
    L=1
    for d in D:
        basic=full//((1<<d)-1)
        choices.append([basic<<a for a in range(gcd(d,L))])
        L=lcm(L,d)
    sizes=[sum(N//d for d in D[i:]) for i in range(len(D)+1)]
    def visit(i,left,own):
        n=left.bit_count()
        if private and n<len(D)-i+int(hole):return False
        if not hole and n>sizes[i]:return False
        if i==len(D):return bool(n)==hole
        if not left:return not private
        for row in choices[i]:
            unique=row&left
            if private:
                if not unique:continue
                updated=[x&~row for x in own]
                if not all(updated):continue
                updated.append(unique)
            else:updated=[]
            if visit(i+1,left&~row,updated):return True
        return False
    return visit(0,full,[])

@lru_cache(None)
def cover(D):
    return search(D,private=False)

def scan(rows):
    assert len({d for a,d in rows})==len(rows)
    N=lcm(*(d for a,d in rows))
    seen=set()
    for x in range(N):
        hits=[d for a,d in rows if (x-a)%d==0]
        assert hits
        if len(hits)==1:seen.add(hits[0])
    assert len(seen)==len(rows)

def cores():
    out={}
    for m,x,Z in [(3,67,(0,0,1,1,11,7,5,13,31)),
                  (6,51,(0,1,1,0,11,3,5,33,15))]:
        D=(2,m,8,9,12,18,24,36,72)
        out[D]=tuple(zip(Z,D))+(((x+8)%16,16),(x,144))
    for m in (3,6,12):
        R=((0,2),(1,4),(3%m,m),(5,9),(13,18),(35,36),(3,16),(7,24),
           (11,48),(43,144),(47,72),(11,32),(91,288))
        out[tuple(sorted(d for a,d in R[:9]))]=R
    return out

def small():
    for k,target in enumerate((0,0,0,0,1,4,15,65,318),1):
        pool=list(candidates(k,k-1))
        good=[D for D in pool if search(D)]
        bad=[D for D in good if search(D,True)]
        print('k',k,'tested',len(pool),'MIN',len(good),'with holes',len(bad))
        assert len(good)==target and set(bad)==(set(cores()) if k==9 else set())
    for S,R in cores().items():
        assert search(S)
        scan(R)
        assert S==tuple(sorted(d for a,d in R[:9]))
        N=lcm(*(d for a,d in R))
        assert R[-1][1]==N and N not in S and N%3==0
        tried=0
        for t in range(1,len(R)-9):
            for m,_ in powers(t-1):
                M=m*lcm(*S)
                for T in combinations(sorted(set(divisors(M))-set(S)),t):
                    D=tuple(sorted(S+T))
                    if lcm(*D)!=M:continue
                    tried+=1
                    assert not search(D)
        print('core',S,'extension at',len(R),'smaller tested',tried,flush=True)

def eleven():
    count=good=0
    found=set()
    for D in candidates(11,9):
        count+=1
        if not search(D):continue
        good+=1
        if any(cover(S) for S in combinations(D,10)):found.add(D)
    expected={tuple(sorted(S+T)) for S in cores() if lcm(*S)==72
              for T in combinations((16,48,144),2)}
    assert found==expected and len(found)==6
    print('k 11 candidates',count,'MIN within budget',good,'rho=9',len(found),'rho=10',0,flush=True)

def seeds():
    scan(((0,2),(0,3),(1,4),(1,6),(11,12)))
    D=(2,3,5,8,10,12,15,20,24,30,40,120)
    scan(tuple(zip((0,0,0,1,1,7,2,9,13,23,19,119),D)))
    scan(tuple(zip((0,0,0,1,1,7,2,3,13,29,13),D[:-1])))
    assert not any(cover(S) for S in combinations(D,10))
    print('k 12 seed, 66 double deletions excluded')

if __name__=='__main__':
    small()
    eleven()
    seeds()
    print('PASS')


