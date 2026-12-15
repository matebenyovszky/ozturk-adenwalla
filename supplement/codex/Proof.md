# Generalised splits. Private proof for review

@matebenyovszky with Codex assistance. 2026-12-12. Priority unconfirmed.

Reference: [Ege Öztürk, September 2026, Problem 10.2, p. 13](https://doi.org/10.13140/RG.2.2.16138.63684). This concerns the split question, separate from Erdős 7 and 273.

## Statement

An irreducible set consists of distinct moduli greater than one admitting a cover of the integers, with no proper subset admitting a cover under **any** reassignment of residues. Let $N$ be its lcm, $e$ a member, $u\ge2$, $w=N/e$, $g=\gcd(u,w)$. Write $D=e_u$ for the part of $e$ supported on primes dividing $u$, and $E=e/D$. Choose $u$ distinct divisors $H_i$ of $E$, indexed from $0$ through $u-1$, with $H_0=1$, $H_{u-1}=E$. Replace $a\bmod e$ by $a+eb_i\bmod uDH_i$, where the $b_i$ run over the residues modulo $u$.

1. For fixed $u,w$ the split is guaranteed to preserve irreducibility for every admissible input with these parameters **if and only if** $g=1$. The converse is existential for each pair.
2. If $g>1$, for **every sufficiently large input size** $k$ there are counterexamples with these parameters, all output moduli distinct, and $k=1+F(N)$, where $F(n)=\sum_{p\mid n}v_p(n)(p-1)$. The displayed output contains a cover with at most $C(u,w)$ rows independent of $k$, using exactly $u/g$ new rows. No subcover, even with reassignment, can use fewer new rows.
3. Allowing the parameters to vary, for **every** $k\ge8$ a binary split can leave a five-row cover, even with the displayed residues. Thus $k-4$ of the $k+1$ output rows can be dropped, the absolute maximum. The earlier finite check in ozturk_102.py handles the absence of counterexamples for $k\le7$ separately. Parts 1–3 below do not require that finite check.

## Projection

The split covers the replaced class since for $x=a+ey$ we can choose $b_i\equiv y\bmod u$ and $DH_i\mid e$. For a prospective covering subfamily with arbitrary residues, the surviving old rows miss a residue modulo $N$ by irreducibility. Look at its $u$ lifts modulo $uN$. Since
$$
\gcd(uDH_i,N)=DH_i\gcd(u,(E/H_i)w)=gDH_i,
$$
a new row hits at most $g$ of these lifts (the step $N$ has order $u/g$ modulo its modulus). At least $u/g$ new rows are needed.

For $g=1$ all new moduli are fresh since none divides $N$. Every missed residue requires every new row, in particular the row of modulus $ue$. All missed residues therefore have the same projection modulo $e$. Restoring this one class modulo $e$ to the surviving old rows gives a cover. Irreducibility forces every other original row. This proves sufficiency.

## A digit construction with a proof against reassignment

Build a period starting at $P=1$. At an ordinary step multiply $P$ by a prime $p$. Set $j=v_p(P)+1$. Use $p-1$ distinct labels $d$ dividing $P$ and prime to $p$, one per $t=1,\ldots,p-1$. Use the row
$$
x\equiv t p^{j-1}\pmod{p^j},\qquad x\equiv0\pmod d
$$
of modulus $p^j d$. After the step only zero is missed modulo $pP$ under the displayed assignment, by induction on the first nonzero digit. At the final step use $p$ labels and all $p$ digits including zero. This covers. At different steps the moduli are distinct since each new modulus divides the enlarged period and fails to divide the previous one. Their lcm is the final period.

Under any reassignment each retained row of this step can hit at most one of the $p$ lifts of any previously missed residue. In an ordinary step the number of missed residues cannot decrease, and becomes at least two if any row is deleted. At the final step a cover requires all $p$ rows. Each must hit a lift of every missed point, so these points must agree modulo every $p^{j-1}d$ of this step. If their lcm is the previous period, there is at most one such point. Hence no deletion at any step is possible. This proves irreducibility, and the construction has $1+F(N)$ rows.

## Construction for any fixed bad pair

Assume $g>1$. Choose primes $r>q>\max(u,w,2)$. Put $L=\operatorname{lcm}(1,\ldots,q)$, $K=r+2u+2$, $h=L^K2^a$ with $0\le a<r-1$. Write $h=TA$, $w=bc$ with $T,b$ the parts supported on primes dividing $u$. Put $D=T/b$, $B=A/c$. These are integers since $w\mid L$. Then $h=wDB$, $q^K\mid B$, and $v_p(D)>v_p(L)$ for all $p\mid u$.

Build the ordinary digits of $h$ in two passes.

* Visit primes $p\le q$ in increasing order. For $p\nmid u$ process all levels, and for $p\mid u$ process just $v_p(L)$ levels. In this pass use label $t$ for digit $t$. Every $t<p$ divides the product already processed since $t\mid L$ and its prime factors are smaller than $p$.
* Finish the remaining levels of the primes dividing $u$, using label $q^t$ for digit $t$. These labels are available since $t<p\le u<K$.

Now append $n\ge1$ digits of $r$. On every level use the $r-1$ labels
$$
T,\quad A,\quad 1,q,\ldots,q^{r-4}
$$
for the nonzero digits. They are distinct since $T>1$, $q\nmid T$, $q^K\mid A$. At the last level add label $DB=h/w$ for digit zero. It has both a prime of $u$ and the prime $q$, so differs from all other labels. The last labels have lcm $h$ since they include $T,A$. The digit lemma applies with previous period $h r^{n-1}$. Thus $N=h r^n$, $e=DBr^n$, $e_u=D$, $E=Br^n$, and the residue of $e$ is zero.

Take $b_i=i$, $H_0=1$, $H_i=q^{u+i}$ for $1\le i\le u-2$, $H_{u-1}=E$. Empty index ranges are allowed. The first $u-1$ labels divide $B$. Each corresponding new modulus has no factor $r$, exceeds the first-pass valuation bound $v_p(L)$ on primes $p\mid u$, and has $q$-valuation zero or greater than $u$. Second-pass rows have $q$-valuation in $[1,u-1]$. Thus these new rows are fresh. The last modulus $ue$ contains $r^n$ and its label $uDB$ differs from $DB$ and contains both types of primes, so is also fresh.

Keep only the ordinary rows of $h$ and the new rows with $g\mid i$. The former miss exactly $h\mathbb Z$. For $x=hz$ take $0\le i<u$ with $i\equiv wz(r^n)^{-1}\pmod u$. Then $g\mid i$, hence $i\ne u-1$. Since $H_i\mid B$,
$$
hz-ei=DB(wz-r^n i)\equiv0\pmod{u D H_i}.
$$
This proves the claim without changing residues. The arithmetic implication is checked separately in SplitCore.lean.

Finally $k=F(L^K)+a+n(r-1)+1$. For every $k\ge F(L^K)+r$ choose $a$ as the remainder of $k-1-F(L^K)$ modulo $r-1$, then solve for $n$. At most $F(L^K)+r-2+u/g$ rows remain. Even the list of retained moduli ranges over a finite collection for each fixed pair.

## Five surviving rows for every input size from eight on

Write $k=s+2n+1$ with $s=3$ for even $k$, $s=4$ for odd $k$, $n\ge2$. Use the following digit order.

1. First a binary digit with label 1, then a ternary digit with labels 1,2.
2. Binary levels $2,\ldots,s$ with label 3 at level 2 and label 1 thereafter.
3. Ternary levels $2,\ldots,n$ with labels 1,2 on the nonzero digits, plus $2^s$ for digit zero at the last level.

The last labels have lcm $2^s$, so the digit lemma gives irreducibility and period $N=2^s3^n$. Take $e=2\cdot3^n$ (digit 2 in the last step), $u=2$. Its residue $a$ is even. Choose $b_0\in\{0,1\}$ with $a+eb_0\equiv0\bmod4$, and $b_1=1-b_0$. The new moduli $4,4\cdot3^n$ are both fresh since $s\ge3$ and $n\ge2$. The first four ordinary rows, of moduli $2,3,6,12$, miss only zero modulo 12. The new row $0\bmod4$ completes them.

For completeness no distinct cover can use four or fewer moduli. Without 2 the sum of the four largest available reciprocals is at most $1/3+1/4+1/5+1/6<1$. With 2 restrict to the opposite parity. An even modulus $2d$ becomes $d$, an odd modulus $d$ stays $d$. Among the three other moduli only 4 can give 2, and only 3 and 6 can give 3. Without 4 the sum is at most $1/3+1/3+1/4<1$. With 4 restrict again to the opposite parity in the rescaled variable. Each of the remaining two effective moduli is at least 3 before this last restriction. Both would need to become 2, requiring two copies of effective modulus 4, which only original modulus 8 can give. This is impossible.

## Verification scope

Run python -B -W error split_family.py. It checks explicit CRT rows, label availability, the final lcm test, all collisions and the residue identities on the missed progression. Small periods are scanned in full. These tests supplement the proofs. Lean checks only the arithmetic implication in the fixed-pair construction. No claim of complete Lean formalisation or literature priority is made.
