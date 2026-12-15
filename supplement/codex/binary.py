"""Exact sizes after one binary generalized split. Private proof and finite tests.
@matebenyovszky with Codex assistance. 2026-12-13. No priority claim.
Run python -B -W error binary.py alongside spectrum.py.
Reference Ege Ozturk, Problem 10.2, doi:10.13140/RG.2.2.16138.63684.

Given an irreducible set D of k distinct moduli >1 and any of its
covering assignments, replace the row a mod e by a+be mod 2A and
a+(1-b)e mod 2e, where A is the 2-part of e, A<e, b=0 or 1. Require
distinct output moduli. Write r for the least size of a covering
subset under arbitrary reassignment and s for the least size with
the displayed residues. Thus 5<=r<=s<=k+1.

THEOREM. At k=5,6,7 the only pair is (k+1,k+1). At k=8 the exact
pairs are (5,5),(5,8),(6,6),(6,7),(7,7),(7,8),(9,9). For all k>=9
both separate ranges are the entire interval [5,k+1], and (r,r) is
attainable for every r in it. The joint ranges up to k=10 are
computed exactly below. We make no claim to a complete list of all
off-diagonal pairs at larger sizes.

Moreover, in the slice r=5 with e even the exact range of s is
{5,k} for 8<=k<=11 and {5,k-2,k} for k>=12.

Finite proof. Use the MIN bound, support criterion, translation
symmetry and private-point tests of spectrum.py. Generate every MIN
set through size ten. They are irreducible by the preceding theorem,
also rechecked by testing containment here. A smaller covering
subset would contain a MIN set. Thus r for each possible split is
found by looking for containments of these same MIN sets (size at
most k). If none, r=s=k+1. The split always covers, since A divides
e and the two values b,1-b partition the removed row by lift.
Otherwise enumerate ALL covering assignments of D up to translations.
These are private by irreducibility. Translating an old residue a
may change its chosen representative by a multiple of e, which
just permutes the two possible b's. Try both. Directly test all
subsets of displayed rows for coverage of a period. No heuristic
or cutoff is used. Size five has the unique set (2,3,4,6,12).

Propagation. The operation delta from spectrum.py adds 0 mod 2 and
sends every (a,d) to (2a+1,2d). It commutes with the binary split.
It preserves irreducibility and raises each of k,r,s by one. For s
the new 2 is compulsory and the odd progression gives the old test.
For r apply the two-parity argument in spectrum.py to the output.
Therefore the diagonal examples (r,r) at k=9 give r>=k-4 for each
larger k. To get all remaining values it suffices to realize (5,5)
at every size k>=8 and apply delta.

The following elementary device gives (5,5). Start with period P=1.
On multiplying P by p at its j-th p-digit use p-1 rows of modulus
p^j*d, one per t=1,...,p-1, with distinct d|P coprime to p. Impose
residues t*p^(j-1) mod p^j and 0 mod d. This leaves exactly zero
mod pP uncovered, inductively. Add digit zero with a further label
on the final step. Every new row has a fresh modulus. Even under
reassignment, each row of this step hits at most one lift of each
previously missed point. Ordinary steps preserve at least one miss,
at least two after any deletion. At the final step all p rows are
necessary. If the lcm of p^(j-1)*d over the final rows is the old P,
then the missed points must agree modulo P for every final row to
hit a lift of each. Thus the starting family is irreducible.

Write k=a+2n+1 with a=3 or 4, n>=2. Use the first binary digit
with label 1, the first ternary digit with labels 1,2, then binary
digits 2 through a with label 3 on level 2 and 1 thereafter. Use
ternary digits 2 through n with labels 1,2 and add 2^a for the
last zero digit. The final lcm test holds. Split e=2*3^n so the
new 4 is 0 mod 4 (choose b accordingly). Both 4 and 4*3^n are
fresh since n>=2 and a>=3. The four first rows 2,3,6,12 miss
only zero mod 12, giving (5,5).

Structure when r=5 and e even. The output contains 2,3,4,6,12.
The new 2e cannot be in that list, as that would require e=2,3
or 6, itself absent from the output. Some new label must be in
the list by irreducibility, so 2A=4 and the four rows 2,3,6,12
are old. Call the k-4 other input rows the extras, including e.
On the parity not covered by 2, rows 3 and 6 must hit different
ternary values and 12 must hit the third T, by private points.
The four old rows leave exactly one cell (B,T) modulo 12, with
B a residue mod 4. Each extra has a private point there. The
new 4 either hits B, giving s=5, or it hits the other residue C
of the same parity. In the latter case the new 2e agrees with
the old e throughout B, and all extras (with 2e replacing e)
remain mandatory. Row 2 is mandatory too. All other even moduli
hit only the opposite parity. If the odd rows could cover the
parity served by 2 they would cover Z by their odd period,
contradicting input irreducibility. The new 4 can replace 12,
so s<=k.

If either 3 or 6 is omitted in a displayed cover, the corresponding
cell (B,L) for its ternary value L must be covered by extras alone,
also true with the old e restored. In the input move that omitted
row to T, and 12 to (C,L). With 2 and the other ternary row this
leaves just (B,L) for extras. Any extra divisible by 3 had to
serve T so would now be unnecessary, contrary to irreducibility.
Hence all extras are prime to 3. Conversely if all extras are prime
to 3 their classes on B cover every ternary value by CRT since
they cover (B,T). Thus 2, the new 4 and the extras suffice,
and s=k-2 since (C,T) needs 4 or 12 by the old private point
of 12 (the new 2e is a subset of the old e). With an extra
divisible by 3 both ternary rows remain compulsory, so s=k.
In the preceding digit construction e is divisible by 3, hence
the opposite choice of b gives (5,k) for every k>=8.

For s=k-2 via extras prime to 3, write the old period as 2^a*3*M,
gcd(M,6)=1. M>1 because e=2 times an odd factor >1. For k<=11
the budget implies a+F(M)<=8, a>=2. Thus M is 5 or 7. A maximal
odd prime axis q=M needs q multiples, all among the extras, each
of form q*2^j with j<=a. For 7 we have a<=2. For 5 we have a<=4,
but e=10 forces the absence of 20 for freshness. Both counts fail.

For every a>=5 take k=a+7 and start with the same four rows
2,3,6,12 as in the digit construction. Add binary levels 3..a
with label 1. Then take five rows 5*d with distinct labels
1,2,8,16,2^a, residue zero modulo d and all five residues modulo
5 bijectively. They cover the remaining multiples of 2^a*3.
To prove irreducibility under reassignment, consider the four
binary residues mod 4. Row 2 can remove two. Rows 3,6,12 taken
together can remove all ternary values on at most one further
binary residue, and only if all three are present. On every
still available binary residue fix one missed ternary value.
At least one such binary residue remains, at least two after
a deletion so far. Each higher binary level can hit at most
one lift of each remaining binary residue, hence the same
counts hold through level a even allowing further deletions.
All five final rows are necessary on any surviving point since
the 5-coordinate is free. The label 2^a forces a unique surviving
binary residue. Thus no deletion works. Splitting e=10 gives
fresh rows 4 and 20, and all extras are prime to 3. This realizes
(5,k-2) by selecting the new 4 on the same mod-4 residue as 12.
"""
from spectrum import candidates,search,lcm,gcd,combinations
if not __debug__:raise RuntimeError('Assertions required')

def assign(D):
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
        if n<len(D)-i or n>sizes[i]:return
        if i==len(D):
            yield ()
            return
        for a,row in enumerate(choices[i]):
            unique=row&left
            if not unique:continue
            updated=[x&~row for x in own]
            if not all(updated):continue
            for T in visit(i+1,left&~row,updated+[unique]):yield (a,)+T
    return visit(0,full,[])

def shown(R,r=5):
    N=lcm(*(d for a,d in R))
    full=(1<<N)-1
    masks=[(full//((1<<d)-1))<<(a%d) for a,d in R]
    for i in range(r,len(masks)+1):
        for S in combinations(masks,i):
            v=0
            for z in S:v|=z
            if v==full:return i
    raise AssertionError('not covered')

def pairs(limit=10):
    good=set()
    for k in range(5,limit+1):
        examples={}
        cur={D for D in candidates(k,k-1) if search(D)}
        if k==5:assert cur=={(2,3,4,6,12)}
        good.update(cur)
        total=0
        for D in sorted(cur):
            assert not any(S in good for j in range(5,k) for S in combinations(D,j))
            for i,e in enumerate(D):
                A=e&-e
                if A==e or 2*A in D or 2*e in D:continue
                X=tuple(sorted((set(D)-{e})|{2*A,2*e}))
                r=next((j for j in range(5,k+1) if any(S in good for S in combinations(X,j))),k+1)
                if r==k+1:
                    examples.setdefault((r,r),(D,e,'any assignment'))
                    continue
                total+=1
                for Z in assign(D):
                    for b in (0,1):
                        R=[(a,d) for a,d in zip(Z,D) if d!=e]+[(Z[i]+b*e,2*A),(Z[i]+(1-b)*e,2*e)]
                        s=shown(R,r)
                        assert r<=s<=k+1
                        examples.setdefault((r,s),(D,e,Z,b))
        print('k',k,'MIN',len(cur),'reducible moves',total,'pairs',sorted(examples),flush=True)
        for key in sorted(examples):print(key,examples[key])
        if k<=7:assert set(examples)=={(k+1,k+1)}
        if k==8:assert set(examples)=={(5,5),(5,8),(6,6),(6,7),(7,7),(7,8),(9,9)}
        if k>=9:assert all((r,r) in examples for r in range(5,k+2))

if __name__=='__main__':
    pairs()
    print('PASS')

