"""Answer to Ege Ozturk, Problem 10.4. Private verification code.
@matebenyovszky with Codex (Sol). Run python -B -W error ozturk_104.py.
No claim of priority. Check for antecedents before any release.

Reference. Ege Ozturk, Irreducible covering systems: the largest
modulus, the maximal reciprocal sum, and exact values for at most
nineteen moduli, September 2026, Proposition 9.2 and Problem 10.4,
https://doi.org/10.13140/RG.2.2.16138.63684 .

For each k consider sets D of k distinct integer moduli >1.
Call such a set MIN if it supports at least one choice of residues
covering the integers for which each row has a private point, i.e.
a point covered by exactly that row. Call it IRR if it admits a
covering but no proper subset does, even choosing all residues anew.
Every IRR set is MIN. We show that MIN implies IRR exactly for
k<=10. Ozturk reports coincidence for k<=9. The example separating
them at every size >=11 needs no exhaustive search. The extension
from 9 to 10 uses the small finite calculation below.

1. Counterexample at k=11 and propagation

Pairs below are (residue, modulus). Use
 (0,2), (0,3), (1,8), (1,9), (11,12), (7,18), (5,24),
 (13,36), (31,72), (3,16), (139,144).
The first nine cover all of Z except 67 mod 72. Its two lifts
67 and 139 mod 144 are covered by the final two rows. In order,
private witnesses are
        2, 15, 17, 37, 11, 7, 5, 13, 31, 67, 139.
The first nine moduli alone cover after interchanging residues
13 and 31 on moduli 36 and 72. Direct checks are below.

Use the familiar delta operation, recalled in Ozturk Remark 6.5.
Insert (0,2) and replace every (a,m) by (2a+1,2m). The new set
has size one greater and distinct moduli. It covers even and odd
integers separately. Any private point x becomes 2x+1, and 0 is
private for (0,2). Applying the same operation to any covering on
a proper subset again gives a covering on a proper subset. Thus
the separation holds for all k>=11.

2. Small periods suffice for a separating example at k<=10

Let N=lcm D and F(N)=sum_{p^a||N} a(p-1). We give the digit
argument explicitly. View integers mod N via CRT as a product of
base-p digits. A row tests the first v_p(m) digits on each prime
p dividing its modulus m. Give each p-digit p-1 slots. In any
minimal covering, every nonempty set J of digits is met by
strictly more rows than its total number w(J) of slots.

Otherwise take a counterexample J minimal by inclusion. Match
the rows meeting J to distinct slots in J that they test. To see
Hall's condition, for any subfamily of these rows let T be its
union of tested positions in J. For T=J the desired bound is the
counterexample inequality. For proper T, rows meeting J minus T
are disjoint from the subfamily and number more than w(J minus T),
so subtraction proves the bound. Avoid every matched row at its
assigned digit, since at most p-1 values are forbidden there. All
remaining rows are independent of these digits, so alone they
cover the entire product. This contradicts minimality, as at least
one row met J by definition of N.

In particular k>=1+F(N), the usual Jenkin-Simpson bound. Moreover
if equality holds then deleting any one row leaves a perfect
matching of all slots to the remaining rows by Hall, since any
set of slots is supported on some J and at most one row was lost.
For every proper subset S of D, omit a row outside S. The matching
shows |S|<=F(lcm S), as each of its rows is matched to a slot
occurring in its lcm. A covering on a proper subset could be
thinned to a minimal covering on a proper subset S, impossible.
Thus every MIN set at equality is IRR.

Consequently any separating example at k<=10 has F(N)<=k-2<=8.
Only primes 2,3,5,7 may occur. The code enumerates every possible
exponent tuple satisfying this budget and every k-subset of the
divisors >1 whose lcm is N. The support test is the digit inequality
on one digit: each p^e dividing N must divide at least p rows.

3. Exact decisions for a fixed tuple

Search rows in increasing modulus order. Before using modulus m,
let L be the lcm of earlier moduli. Translation by a multiple of L
leaves all earlier residues fixed and permutes possible residues at
m within each class modulo gcd(L,m). It preserves coverage and the
private point condition while translating all future choices. Thus
it suffices to try 0,...,gcd(L,m)-1. There is no search cutoff.

For MIN, use period lcm D. Track the set still missed and for each
assigned row its set of points covered by it alone so far. These
private sets can only shrink. Prune if any is empty, if too many
points remain for the sum of remaining row sizes, or if there are
fewer uncovered points than future rows, each needing its own new
private point. At full depth test complete coverage. A successful
witness is also checked directly point by point.

For each successful set test each single deletion for ordinary
coverability, allowing all residues to change and rows to be
redundant. Again use the lcm of the current list as period, with
only the union-size bound and the translation reduction. One
successful deletion would disprove IRR. Conversely, if any proper
subset covers then an extension to a single deletion covers. All
such tests below are negative.
"""
from functools import lru_cache
from itertools import combinations, product
from math import gcd,lcm,prod
if not __debug__:
    raise RuntimeError("Enable assertions")


def misses(rows,private=False):
    N=lcm(*(m for a,m in rows))
    holes=[]
    own=[[] for _ in rows]
    for x in range(N):
        hits=[j for j,(a,m) in enumerate(rows) if x%m==a]
        if not hits:
            holes.append(x)
        elif len(hits)==1:
            own[hits[0]].append(x)
    if private:
        assert all(own)
    return holes


def example():
    R=((0,2),(0,3),(1,8),(1,9),(11,12),(7,18),(5,24),
       (13,36),(31,72),(3,16),(139,144))
    S=R[:7]+((31,36),(13,72))
    points=[2,15,17,37,11,7,5,13,31,67,139]
    assert len({m for a,m in R})==len(R)
    assert misses(R[:9])==[67]
    assert not misses(R,True)
    assert not misses(S)
    assert {m for a,m in S}<{m for a,m in R}
    for j,x in enumerate(points):
        assert [i for i,(a,m) in enumerate(R) if x%m==a]==[j]
    print("Separating set",R)
    print("Private points",points)
    print("Proper covering subfamily with changed residues",S)


def data(D):
    N=lcm(*D)
    full=(1<<N)-1
    L=1
    options=[]
    for m in D:
        # Bit x denotes x mod N. The geometric sum has ones
        # at 0,m,2m,...,N-m. Shift to the chosen residue.
        basic=full//((1<<m)-1)
        options.append([(a,basic<<a) for a in range(gcd(L,m))])
        L=lcm(L,m)
    capacity=[0]*(len(D)+1)
    for i in reversed(range(len(D))):
        capacity[i]=capacity[i+1]+N//D[i]
    return full,options,capacity


def minimal_witness(D):
    full,opts,cap=data(D)

    def visit(i,left,own):
        if i==len(D):
            return () if left==0 else None
        if not len(D)-i<=left.bit_count()<=cap[i]:
            return None
        for a,mask in opts[i]:
            unique=left&mask
            if not unique:
                continue
            prev=[s&~mask for s in own]
            if not all(prev):
                continue
            suffix=visit(i+1,left&~mask,prev+[unique])
            if suffix is not None:
                return ((a,D[i]),)+suffix
        return None

    return visit(0,full,[])


@lru_cache(None)
def coverable(D):
    full,opts,cap=data(D)

    @lru_cache(None)
    def visit(i,left):
        if left==0:
            return True
        if left.bit_count()>cap[i]:
            return False
        return any(visit(i+1,left&~mask) for a,mask in opts[i])

    ans=visit(0,full)
    visit.cache_clear()
    return ans


def audit():
    P=(2,3,5,7)
    for k in range(1,11):
        periods=tried=survive=positive=deletions=0
        sizes={}
        budget=k-2
        for A in product(*(range(1+budget//(p-1)) for p in P)):
            if sum((p-1)*e for p,e in zip(P,A))>budget:
                continue
            N=prod(p**e for p,e in zip(P,A))
            divisors=[d for d in range(2,N+1) if N%d==0]
            if len(divisors)<k:
                continue
            periods+=1
            powers=[(p,p**e) for p,a in zip(P,A) for e in range(1,a+1)]
            for D in combinations(divisors,k):
                if lcm(*D)!=N:
                    continue
                tried+=1
                if any(sum(m%q==0 for m in D)<p for p,q in powers):
                    continue
                survive+=1
                wit=minimal_witness(D)
                if wit is None:
                    continue
                assert tuple(m for a,m in wit)==D and not misses(wit,True)
                positive+=1
                sizes[N]=sizes.get(N,0)+1
                for i in range(k):
                    assert not coverable(D[:i]+D[i+1:]),(D,wit,i)
                    deletions+=1
        print("k",k,"periods",periods,"tuples",tried,"supported",survive,
              "minimal",positive,"by period",sizes,"deletions",deletions)
        assert deletions==k*positive


if __name__=="__main__":
    example()
    audit()
    print("PASS")

