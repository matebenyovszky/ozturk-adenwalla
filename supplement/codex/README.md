# Two split and reassignment problems for integer covering systems

Verification material for the accompanying preprint by Máté Benyovszky. OpenAI Codex prepared these checks. See the paper for attribution, scope and references.

## Questions and answers

We address Problems 10.2 and 10.4 in [Ege Öztürk, September 2026, p. 13](https://doi.org/10.13140/RG.2.2.16138.63684). The negative answers concern these two questions. The general extremal problems for covering systems remain separate.

Let $D$ be a set of $k$ distinct integers greater than one. A covering assignment chooses one residue modulo each of them and covers all integers. Write MIN if some covering assignment has a private point for every row. Write IRR if a cover exists and no proper subset can cover even after choosing all residues anew. For any covering set let $\rho$ be the smallest number of moduli that suffice after this reassignment. Thus IRR means $\rho=k$.

**10.4.** For MIN sets the exact range of $\rho$ is as follows.

| Input size | Possible minimum sizes after reassignment |
|---|---|
| Below 5 | No covering sets |
| 5 through 10 | $k$ only |
| 11 | 9 or 11 |
| Every $k\ge12$ | Every integer from 9 through $k$ |

At size 11 precisely six sets of moduli separate the two properties. For arbitrary sizes exactly five distinct nine-element sets can occur as proper covering subsets. Two first embed at size 11 and three at 13, each at every size thereafter. The proof, explicit witnesses and finite verification are in [spectrum.py](spectrum.py). The proof reduces the search by counting digit slots and by considering assignments with private points and a hole. The earlier [eleven-row example](ozturk_104.py) also has a [Lean proof](Ozturk104.lean) over the integers.

**10.2.** Put $N=\mathrm{lcm}(D)$ and $w=N/e$ for a split of $e\in D$ into $u$ rows with Öztürk's endpoint convention. The universal guarantee for fixed $(u,w)$ is precisely $\gcd(u,w)=1$. For every other pair there are counterexamples at every sufficiently large size, with a bounded number of surviving rows and all output moduli distinct. At least $u/\gcd(u,w)$ new rows are needed and this many suffice in the examples. See [Proof.md](Proof.md) and [split_family.py](split_family.py). The [first failure at eight](ozturk_102.py) includes the general, possibly nonbinary, exclusion at smaller input sizes.

For binary splits of IRR inputs, let $s$ be the minimum for the displayed output assignment and let $r$ be $\rho$ of the output. At $5\le k\le7$ only $(k+1,k+1)$ occurs. At $k=8$ the joint list is
$(5,5),(5,8),(6,6),(6,7),(7,7),(7,8),(9,9)$.
For every $k\ge9$ every diagonal pair from $(5,5)$ through $(k+1,k+1)$ occurs, so this also gives both separate ranges. The [full binary argument](binary.py) gives the joint lists through ten, and all $k$ in the slice $r=5$ with $e$ even. The remaining off-diagonal possibilities beyond ten have not been classified.

## Reproduction and limits

Run Python 3.12 with assertions enabled in this directory.

~~~sh
python -B -W error replay.py
~~~

This runs all seven checks and compares the two finite computations of the binary joint ranges. The first implementation uses translation by earlier periods. The second uses independent prefix-tree symmetries, a different cover search and a different enumeration of candidate supersets. Both use the same mathematical reduction. The counts for small MIN sets agree with Öztürk's reported figures. These counts, the Jenkin–Simpson bound, Hall's theorem and the delta operation are background ingredients.

The two Lean files may be run separately in a mathlib environment with Lean 4.33.1 and mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

~~~sh
lean -j1 Ozturk104.lean
lean -j1 SplitCore.lean
~~~

The kernel verifies the concrete size-11 example and the congruence lemma in the fixed-pair construction. The general theorems use the written arguments and the finite code above. See [kernel.log](kernel.log) for the kernel's axiom reports.
