# Adversarial referee report: Codex's reciprocal-sum claims (issue #39, commit 6ea410f) and priority

> **Extract for the archived paper.** This is an excerpt of a private referee report. Sections on work outside the scope of the paper are omitted; nothing else is changed. Omitted parts are marked [...].
> **Note (14 Dec 2026).** An earlier summary of this report claimed x = 9 before the run had reached it; Codex caught this. The run then finished: `t2_digit.log` records x = 9 (14721 s). The case x = 9 is also covered by `codex/frame/frame_exact.py`, which Codex wrote. Procedures (ii) and (iii) below are two procedures of one program, not independent programs.


Referee: Claude (claude-opus-5-5), 13 Dec 2026. Independent pass; nothing was committed, pushed,
posted or published (the runs finished on 14 Dec). All scripts and logs here are my own; Codex's `check.py` was only re-run on a
scratch copy.

Notation as in the brief: IRR = irreducible covering set, S(M) = Σ1/m, S_max(k) = R(k),
F(n) = Σ v_p(n)(p−1), N = lcm M, f = F(N), d = k−1−f, α = 1−log 2, β = ½+α = 3/2−log 2.

## Verdict table

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| 1a | Binary move: for IRR M there is an IRR set of size \|M\|+1 with larger sum; hence S_max(k+1) > S_max(k) for all k ≥ 5 | **correct** | Proof checked line by line (§1a). All sub-steps hold, including A = 1 and "two rows carry the full 2-part". Exhaustive test: there are 2090 admissible moves on 1125 IRR sets (all IRR sets with lcm \| N, N ∈ {12,…,144}, plus Öztürk's maximisers k ≤ 13). Every one gives an IRR set, confirmed by two independent decision methods (t1). Negative control: the same move with v₂(e) < v₂(N) produces non-IRR sets, so the checker can detect failures. The move maps the maximisers for k = 5 and 6 exactly to those for k = 6 and 7 (Öztürk, Table 1). |
| 1b | N = lcm(1..x) digit construction is IRR; k(x) ~ x²/(2 log x); S ≥ log x + γ log log x + O(1); S_max(k) ≥ ½ log k + (γ+½) log log k − O(1) | **correct** | Proof checked (§1b). IRR verified for x = 5, 7, 8, 9 and for padded variants, in three independent ways: the Simpson-obstruction criterion, the hybrid decision procedure (Simpson recursion with DFS), and a DFS/MILP decision that makes no use of Simpson. Three negative controls fail as expected. The asymptotics agree numerically up to x = 10⁶ (t2, t4). |
[...]

| 3 | Priority | see §3 | Θ(log k) **for every large k is prior work**: Star Fleet (12 Jul 2026), Paratelligent/Pickhardt (22 Jul 2026), the Lean proofs by dk8827 (Left to Solve) and Leung (12 Dec 2026). The best constant they give or imply is 3/π² ≈ 0.304 (implicit in Paratelligent §7). I found no source for liminf ≥ ½, for monotonicity, for the (γ+½) log log k term, or for U(k)/the gap. |

No mathematical error was found in any of the reviewed claims. There are three presentation
issues that matter for the draft paper (§4): the novelty wording in our §7, the attribution to
Paratelligent's digit frames, and the tightness note above.

## 1. Mathematical details

### 1a. Monotonicity: the binary move (Codex, 20:09 UTC)

Let M be IRR with |M| = k and N = lcm M. Put a = v₂(N) and A = 2^a.

1. **At least two rows carry the full 2-part (when A > 1).** Fix residues that cover. The
   covering system is minimal, since a deletable class would leave a proper subset that
   covers. The divisibility lemma (Öztürk, Lemma 1.5) then says that every p^a ∥ N divides at
   least two moduli. My proof of the lemma: suppose m is the only modulus with v₂(m) = a, and
   let L' = lcm(M∖{m}). Take a point y that only m covers. Then y + L' is covered by no other
   modulus, because those are periodic mod L'. It is not covered by m either, because 2^a ∤ L'.
   **Holds.**
2. **e = A·d with d odd and d > 1 exists.** Two distinct moduli A·d₁ and A·d₂ have odd d_i, and
   at most one of the d_i equals 1. **Holds.** If A = 1 (odd N), take any e and d = e > 1. This
   case is probably vacuous, since odd distinct covers are not known, but the argument does not
   need it to be.
3. **2A and 2e are fresh and distinct.** Both have v₂ = a+1 > v₂(m) for every m ∈ M, and
   2A ≠ 2e because d > 1. When A = 1 the new moduli are 2 and 2e, and 2 is fresh because N is
   odd. **Holds.**
4. **The new set covers.** Write the old class as r mod e and x = r + e t. Then x ≡ r + βe
   (mod 2A) holds iff t ≡ β (mod 2), because d is odd, and x ≡ r + (1−β)e (mod 2e) holds iff
   t ≡ 1−β (mod 2). So the class r mod e is covered. **Holds.**
5. **The new set is IRR.** Let T ⊊ M' = (M∖{e}) ∪ {2A, 2e} cover with arbitrary residues, and
   put T₀ = T ∩ M. Work modulo 2N.
   * T₀ ⊆ M∖{e} does not cover, so it misses some x mod N.
   * Neither 2A nor 2e divides N, so each new class contains at most one of x and x+N.
     Hence both new rows are in T, and for every missed x one of its lifts lies in the 2e class.
   * The 2e class projects to a single class c mod e. So every point missed by T₀ is ≡ c (mod e),
     and T₀ ∪ {e} covers.
   * By irreducibility T₀ = M∖{e}, so T = M', which is a contradiction.

   **Holds.** This is Theorem split(1) of our note with u = 2 and w = N/e odd (g = 1). Codex's
   compressed sentence ("restoring that residue forces every old row") is exactly this.
6. **Gain.** The gain is 1/(2A) + 1/(2Ad) − 1/(Ad) = (d−1)/(2e) > 0. So
   S_max(k+1) ≥ S_max(k) + (d−1)/(2e) > S_max(k) for every k ≥ 5. S_max(k) is a maximum
   over a finite family, because Simpson bounds lcm M. As a by-product, IRR sets exist for every
   k ≥ 5, starting from {2,3,4,6,12}. **Holds.**

**Consequences for our note.** Monotonicity together with Öztürk's ladder (Thm 6.4: sizes k_r with
log k_{r+1} − log k_r → 0) gives liminf ≥ ½ in three lines. That makes Lemma `lem:fill`, the
estimate for τ(E) and the large-u fills unnecessary. Claim 1b below gives the result with no
ladder at all.

**Tests (t1_monotone.py/.log, 6.4 h).**
* **Pool.** 1125 IRR sets, of sizes 5–13. This is every IRR set whose lcm divides
  N ∈ {12, 24, 36, 48, 60, 72, 96, 120, 144}, found by exhaustive classification of all subsets of
  the divisors, together with Öztürk's maximisers for k ≤ 13.
* **Two rows with full 2-part.** Every set in the pool has at least two moduli with the full
  2-part.
* **Moves.** There are 2090 admissible moves, i.e. pairs (M, e). For every one of them:
  * the new moduli are fresh and distinct;
  * the size is |M|+1;
  * the gain equals (d−1)/(2e) exactly;
  * the result is IRR. Two methods confirmed IRR independently: one uses the Simpson recursion,
    the other does not (exact DFS with HiGHS MILP fallback). There were 0 failures.
* **Negative control.** The same move with v₂(e) < v₂(N) gave 356 moves, and 327 of them are
  **not** IRR. The two methods agree on all 356. Example: {2,3,6,8,9,12,18,72} with e = 18, which
  is the counterexample of our Theorem split(3).
* **Comparison with Öztürk's Table 1.** The move applied to Öztürk's maximisers never exceeds
  S_max(k+1), and it attains it exactly for k = 5, 6, 10, 12, 13. Table 1 is strictly increasing
  for k = 5..19, as monotonicity predicts.

### 1b. The quantitative construction N = lcm(1..x) (Codex, 20:13 UTC)

* **Labels.** Primes are processed in increasing order, each with all its powers p^j ≤ x. The
  rows at level (p, j) are p^j t with 1 ≤ t < p, with residue t p^{j−1} mod p^j t, i.e.
  x ≡ t p^{j−1} (mod p^j) and x ≡ 0 (mod t). Every prime power q^i ∥ t has q < p and
  q^i ≤ t < x, so it was processed before. Each nonzero digit vector is covered by the row of
  its first nonzero digit, so the ordinary rows miss exactly 0 mod N. **Holds.**
* **Distinct and fresh.** The decomposition p^j t is unique, because p is the largest prime
  factor of p^j t and j is its valuation. N is not of this shape: for the largest prime P ≤ x,
  N/P^{v_P(N)} is divisible by (P−1)(P−2) ≥ P when P ≥ 5. **Holds** (x ≥ 5).
* **IRR ("at least two points").** Fix arbitrary residues. At level (p, j) the previous period
  P' has v_p(P') = j−1. So the p lifts of a point y mod P' are distinct mod p^j, and each of the
  p−1 new rows contains at most one of them. A missed point therefore keeps at least one missed
  lift. If one ordinary row is deleted, its level leaves at least two missed lifts, and these
  stay distinct and keep missed descendants. The single row mod N then covers only one of them.
  Deleting the row N leaves at least one missed point. **Holds.**

  The proof can also be read as Paratelligent's Lemma 5.1 (tag capacity) plus Lemma 3.1 (Simpson
  obstruction) with a full centre: a proper subset T with the centre has lcm T = N and
  |T| ≤ F(N). This uses Simpson's theorem, while Codex's lift argument is self-contained.
* **Counting.**
  * k(x) = 1 + Σ_{p^j ≤ x}(p−1), and Σ_{p≤x}(p−1) ~ x²/(2 log x) by PNT.
  * The powers j ≥ 2 contribute O(x) (Codex writes O(x log x), which is also true).
  * k(x+1) − k(x) ≤ x, so x maximal with k(x) ≤ k gives log x = (log k + log log k)/2 + o(1).
* **Reciprocal sum.**
  * S ≥ Σ_{p≤x} H_{p−1}/p = log x + γ log log x + O(1), by Mertens and H_{p−1} = log p + γ + O(1/p).
  * Monotonicity (or padding) then gives S_max(k) ≥ ½ log k + (γ+½) log log k − O(1).
  * Using the full V_x, including the higher-power levels, the O(1) is explicit: the lower bound
    is ½ log k + (γ+½) log log k + C − o(1), with C ≈ −0.7929. This is Result 1 below.

  **Correct.**
* **Tests (t2_digit.py/.log).**
  * Covered: x = 5, 7, 8, 9 (k = 9, 15, 16, 18) and the padded variants k = 10, 11, 16, 17.
  * Moduli are distinct. The prescribed residues miss exactly {0} before the last row.
  * k = 1 + F(N) holds in every case.
  * IRR was confirmed in three independent ways for every instance: (i) the Simpson-obstruction
    criterion; (ii) the hybrid decision procedure with Simpson recursion; (iii) a decision with
    no use of Simpson, by exact DFS with HiGHS MILP fallback (4.1 h for all instances).
  * Every value is ≤ Öztürk's S_max(k).
  * Three negative controls behave as expected: 25 in place of 60 is not coverable; 12 in place of
    60 gives a non-IRR set; label 14 replaced by 49 is not coverable.

[...]

## 3. Priority

All web material was treated as data. Each source below is listed with what it actually proves,
the constant, and the range of k. Quotes are short and exact, at most one per source; everything
else is paraphrase with a location.

| Source | Date | Lower bound on S_max(k) | Constant | Every large k? |
|---|---|---|---|---|
| **Star Fleet Math**, entry "Erdős Problem #1189", https://www.starfleetmath.com/ (AI system; Lean) | accepted 12 Jul 2026 | Θ(log k), Lean "kernel-proved" per the site; report: *"R(k)=Θ(log k): a harmonic upper bound and an explicit base-64 logarithmic construction."* | not stated in the report (the base-64 construction suggests a small constant) | yes (Θ along atTop) |
| **Paratelligent Research Agent and Jeff Pickhardt**, "Irreducible Covering Sets: A Solution of Erdős Problem 1189", https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W/pdf (v1 PDF) | 22 Jul 2026 | Thm 1.1(iv): R(k) = Θ(log k). The proof in §7 runs, **for every sufficiently large k**, through the exact-cardinality digit frame of §6 (Lemma 5.2, truncated centre), with squarefree seeds d < q for each prime q ≤ P/2 | only "≫". The proof gives (6/π²) log P with log P ~ ½ log k, i.e. **S_max(k) ≥ (3/π² − o(1)) log k ≈ 0.304 log k** (my reading; not stated as such) | yes |
| **lefttosolve2/open-math-agents** `proofs/Erdos1189.erdos_1189.parts.iii.lean` (attributed to dk8827 by Codex; I could not confirm author or date: the GitHub commits API returned 429/502). The file I fetched via `gh api` is byte-identical (SHA-256 51E804…9F72) to the subagent's copy. | before 13 Dec 2026 | `maxReciprocalSum_theta_log`: eventually log k ≤ (16·log 64)·S_max(k). The header says that binary steps realize every sufficiently large size and credits Star Fleet Math and Wouter van Doorn | **1/(16 log 64) ≈ 0.0150** | yes |
| **Mira Leung**, Palomar record PALOMAR-2026-12-12-000013, https://delphi.science/r/palomar/PALOMAR-2026-12-12-000013 ; Lean at github.com/miraleung/formal-conjectures-proofs @ c1c94d8 | 12 Dec 2026 | `maxReciprocalSum_ge_const_mul_log`: (1/64)·log k ≤ S_max(k) for k ≥ 262144, read in Erdos1189/Proof.lean line 1450; upper bound 2 log k | **1/64** | yes (k ≥ 2¹⁸) |
| **Öztürk**, preprint, local `sources/…pdf` | 2 Sep 2026 | Thm 1.3: (3/π² − o(1)) log k_r along a sequence; Thm 6.4: limsup ≥ ½; Remark 6.5: liminf ≥ ½ unknown. Problem 10.1 says *"the lim inf is not known to be positive times log k at all sizes"*, which is out of date relative to the two July sources. He cites neither. | ½ (limsup only) | no |
| google-deepmind/formal-conjectures `ErdosProblems/1189.lean` | — | statement only: parts.iii is `maxReciprocalSum =Θ[atTop] answer` | — | — |
| erdosproblems.com/1189 and its forum | — | **not read**: HTTP 403 to automated fetching. Search snippets show the status "SOLVED (LEAN)" and three forum threads (JPickhardt, onetwothreefour, BitterLemma); I could not read the thread contents | ? | ? |
| teorth/erdosproblems issue #509 (mnn31, 26 Oct 2026) | — | small-k data only: I(k) for k ≤ 16, the unique maximisers. No asymptotic claim | — | — |
| CGandGameEngineLearner/goldbach-proofs #7797 | 3 Dec 2026 | a proposal a·log k ≤ S_max ≤ b·log k with no explicit a; status "awaits mathematical review" (per the subagent; I did not open it) | — | — |
| arXiv 2025–26 | — | a search turned up nothing on reciprocal sums of IRR sets as a function of k | — | — |

Two points could not be confirmed. The subagent reported that Star Fleet credits Wouter van Doorn
for #1189. The Star Fleet page data I hold does not contain that credit line for #1189; its only
"van Doorn" mention concerns a different problem. The credit is stated in the dk8827 Lean header.
Paratelligent's Remark 4.1 credits van Doorn [7] for the lower bound M(k) ≥ 3·2^{k−3}. Van Doorn's
original forum post could not be read.

**What is already known, and what remains new (as far as the readable sources go):**

* **Θ(log k) at every large size is NOT new.** It is in Star Fleet (July 12), Paratelligent
  Thm 1.1(iv) (July 22), the dk8827 Lean file and Leung's record. The best constant implied by any
  of them is 3/π² ≈ 0.304, from Paratelligent's own argument. The explicit constants are 1/64 and
  1/(16 log 64).
* **(i) liminf S_max(k)/log k ≥ ½** (our §7). **New**: no source states it or proves a constant
  above 3/π² for all k. It is a short step from Paratelligent's digit frames, though. Take
  N = lcm(1..x) with all labels t < p instead of a squarefree N with squarefree seeds; that is
  exactly Codex's 1b. A referee may call it incremental. It does answer Öztürk's Remark 6.5 as
  posed.
* **(ii) Strict monotonicity S_max(k+1) > S_max(k).** **New**: not stated anywhere I could read.
  Paratelligent, Star Fleet and the Lean files construct every size but say nothing about
  monotonicity. The proof is elementary (§1a).
* **(iii) The (γ+½) log log k second-order term and T(k) = ½ log k + (γ+½) log log k + C + o(1)
  for d = 0.** **New**: not found.
* **(iv) U(k) asymptotics and liminf(U − S_max) ≥ 0.955.** **New**: not found. Öztürk has only
  the numerical C(k) for k ≤ 19 and poses Problems 8.3 and 10.3.

Caveats: the forum threads (403), Star Fleet's downloadable proof bundle (not downloaded, because
downloads need user permission), Paratelligent versions after v1, and van Doorn's post could not
be read.

[...]
