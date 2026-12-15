"""Answer to Ege Ozturk, Problem 10.2. Private verification code.
@matebenyovszky with Codex (Sol). Run python -B -W error ozturk_102.py.
No claim of priority. Check for antecedents before any release.

Reference. Ege Ozturk, Irreducible covering systems: the largest
modulus, the maximal reciprocal sum, and exact values for at most
nineteen moduli, September 2026, Problem 10.2 and Theorem 5.1,
https://doi.org/10.13140/RG.2.2.16138.63684 .

Let D be a set of distinct moduli >1 admitting residues that cover Z.
It is irreducible if no proper subset can cover even after choosing
all residues anew. For N=lcm D, e in D, u>=2, let e_u be the part of
e supported on primes dividing u, and E=e/e_u. Take u distinct
divisors h_i of E with h_1=1, h_u=E. The proposed move replaces
e by u*e_u*h_i with residues a+e*b_i, where a is the old residue
on e and the b_i run over all classes mod u.

1. Counterexample

Use these (residue, modulus) pairs:
   (0,2), (0,3), (1,6), (1,8), (2,9), (11,12), (5,18), (53,72).
Their period is 72. They cover, and respectively own private points
   4, 3, 7, 17, 29, 35, 5, 53.
This is checked below using only 72 integers. The set D is
irreducible. Here is a direct proof using the Jenkin-Simpson bound:
a minimal cover of lcm L needs at least 1+F(L) rows, where
F(L)=sum_{p^v||L}v(p-1). A proof is included in ozturk_104.py.
Since F(72)=7 a proper covering subset thinned to a minimal cover
has lcm dividing either 36 or 24. A minimal cover must contain
at least two multiples of its highest prime power on each prime
axis. In fact it needs p such multiples of each p^v||L, by varying
only the last digit on a private point of a row testing that digit.
Alternatively compare every divisor L of 72 with the number of
available moduli dividing L, as checked below. For every proper
divisor L the number is at most F(L). For L=72 any proper subset
has at most 7=F(72) moduli. Thus irreducibility follows for all
possible residue choices.

Choose u=2, e=18, so e_u=2, E=9, h=(1,9), b=(0,1).
The new moduli are 4,36 with residues 1,23. Both are fresh and all
moduli are distinct. Their classes cover the removed class 5 mod 18,
and the resulting set contains the proper covering subfamily
      (0,2), (0,3), (1,4), (1,6), (11,12).
Even the displayed split assignment itself has redundant rows.
This answers Problem 10.2 negatively.

The failure occurs for every initial size >=8. Apply the usual
delta operation, adding (0,2) and sending (a,m) to (2a+1,2m).
It preserves irreducibility: if a covering subset contains modulus
2, restricting to the other parity and dividing out 2 forces all
remaining rows by the original irreducibility. If it omits 2, the
two parities would each require all original moduli, impossible.
It preserves reducibility by applying delta to the smaller cover.
For u=2 the split commutes with delta, since the distinguished e
and e_u double while E remains fixed. Hence one may iterate.

2. A positive case

The move always preserves irreducibility under the weaker hypothesis
              gcd(u,N/e)=1
in place of gcd(u,N)=1 in Theorem 5.1. Thus it works in particular
at e=N. In this case each new modulus u*e_u*h_i has gcd e_u*h_i
with N, so is fresh and its row hits at most one of the u lifts of
any residue from N to uN. The split covers because e_u*h_i divides
e and the b_i exhaust mod u.

Suppose a subset after splitting covers with any new residues. Its
surviving old rows omit at least one point modulo N by irreducibility
before the split. Every omitted point requires all u lifts to be
covered by new rows, hence all u new rows must be present. Moreover
every omitted point must pass the projection of the new row of
modulus u*e, a single class modulo e. Therefore adding that projected
row to the surviving old rows covers Z. Irreducibility of D forces
every old row other than the removed e. This proves the assertion.

3. Sharp size threshold

The generalised split preserves irreducibility for all initial
sizes <=7 whenever the resulting moduli are distinct. Here is a
small finite proof. A possible counterexample must have F(N)<=6,
so only primes 2,3,5,7 may occur. Enumerate all exponent tuples
within that budget and all k-subsets of the divisors >1 with
lcm N and F(N)<k<=7. Require each highest prime power p^a to
divide at least p rows as explained above. Enumerate each e and
u<=tau(N) since u distinct divisors of E are needed. Part 2 lets
us require gcd(u,N/e)>1. Finally enumerate every choice of internal
labels h_i, ignoring order, since irreducibility depends only on
the set of moduli. Neither endpoint can equal the other for u>=2.
This yields precisely the following three possibilities among
initial sets, all with N=48 and k=7, checked by small_cases().

  (2,3,4,6,12,16,48) contains the proper covering subset above.
  (2,3,6,8,16,24,48) cannot cover. Restrict to a class mod 3
  avoiding the rows 3 and 6. The remaining rows have relative
  densities at most 1/2,1/8,1/16,1/8,1/16 there, adding to 7/8.
  (3,4,8,12,16,24,48) has reciprocal sum below one.

Thus none could be the initial irreducible set. In particular
size 8 is the exact threshold for the existence of a counterexample.
"""
from itertools import combinations, product
from math import gcd,lcm,prod
if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(rows,private=None):
    D={m for a,m in rows}
    assert min(D)>1 and len(D)==len(rows)
    N=lcm(*D)
    hits=[[j for j,(a,m) in enumerate(rows) if x%m==a] for x in range(N)]
    assert all(hits)
    if private is not None:
        assert len(private)==len(rows)
        for i,x in enumerate(private):
            assert hits[x]==[i]
    return D


def F(L):
    n=L
    out=0
    for p in (2,3):
        while n%p==0:
            out+=p-1
            n//=p
    assert n==1
    return out


def small_cases():
    P=(2,3,5,7)
    candidates=[]
    for A in product(*(range(1+6//(p-1)) for p in P)):
        f=sum((p-1)*a for p,a in zip(P,A))
        if f>6:
            continue
        N=prod(p**a for p,a in zip(P,A))
        div=[d for d in range(2,N+1) if N%d==0]
        for k in range(f+1,8):
            for D in combinations(div,k):
                if lcm(*D)!=N:
                    continue
                if any(sum(m%(p**a)==0 for m in D)<p
                       for p,a in zip(P,A) if a):
                    continue
                for e in D:
                    for u in range(2,len(div)+2):
                        if gcd(u,N//e)==1:
                            continue
                        E=e
                        while gcd(E,u)>1:
                            E//=gcd(E,u)
                        if E==1:
                            continue
                        labels=[d for d in div if d<E and E%d==0]
                        for Z in combinations(labels,u-2):
                            H=(1,)+Z+(E,)
                            M=tuple(u*(e//E)*h for h in H)
                            assert len(set(M))==u and e not in M
                            if set(M).isdisjoint(D):
                                candidates.append((D,e,u,H))
    expected=[(2,3,4,6,12,16,48),(2,3,6,8,16,24,48),
              (3,4,8,12,16,24,48)]
    assert sorted(d for d,e,u,H in candidates)==expected
    assert {2,3,4,6,12}<set(expected[0])
    assert sum(16*gcd(m,3)//m for m in expected[1] if m not in (3,6))==14
    assert sum(48//m for m in expected[2])<48
    print("Small candidates",candidates)


def audit():
    rows=((0,2),(0,3),(1,6),(1,8),(2,9),(11,12),(5,18),(53,72))
    D=verify(rows,[4,3,7,17,29,35,5,53])
    N=lcm(*D)
    assert N==72
    for L in range(1,N+1):
        if N%L==0:
            cnt=sum(L%m==0 for m in D)
            print("period",L,"available",cnt,"budget",F(L))
            assert min(len(D)-1,cnt)<=F(L)
    u=2
    a,e=rows[-2]
    h=(1,9)
    b=(0,1)
    E=e
    while gcd(E,u)>1:
        E//=gcd(E,u)
    eu=e//E
    assert h[0]==1 and h[-1]==E and all(E%z==0 for z in h)
    assert len(set(h))==len(h)==u and set(b)==set(range(u))
    new=tuple(((a+e*t)%(u*eu*z),u*eu*z) for z,t in zip(h,b,strict=True))
    assert new==((1,4),(23,36))
    after=rows[:6]+rows[-1:]+new
    sub=((0,2),(0,3),(1,4),(1,6),(11,12))
    assert verify(sub)<verify(after)
    assert set(sub)<set(after)
    print("New rows",new,"proper cover",sub)
    small_cases()
    print("PASS")


if __name__=="__main__":
    audit()

