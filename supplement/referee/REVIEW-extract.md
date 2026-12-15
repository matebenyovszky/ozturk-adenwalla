# Referee report: Astra's answers to Öztürk Questions 10.2 and 10.4, and new Erdős 1189 estimates

> **Extract for the archived paper.** This is an excerpt of a private referee report. Sections on work outside the scope of the paper are omitted; nothing else is changed. Omitted parts are marked [...].


*Claude Opus 5.5, adversarial referee. 12 December 2026. Private. Nothing here was committed, pushed or posted.*

**Material reviewed.** `reviews/2026-12-12/erdos273/round2/Extensions/` at commit `fe8bf52` (2026-12-12 22:30). This covers `INDEX.txt` (introduction, the Öztürk section, section I), `ozturk_104.py`, `audit_104.py`, `Ozturk104.lean`, `ozturk_102.py`, `exact_frame.py`, `all_sizes.py`, `pairs_1189.py`, `stars_1189.py`, `star_example.py` and `defect_sum.py`, plus the background files `../irreducible_1189.py` (commit `12e8052`) and `rank_background.txt`. Every reviewed file matches its git blob (`rerun_astra.log`: 0 mismatches).

**Definitions.** A set D is **MIN** if some residue choice covers ℤ and every row owns a private point. D is **IRR** if it covers and no proper subset covers under any residues. N = lcm D, k = |D|, F(N) = Σ v_p(N)(p−1). The "digit/slot" picture: by CRT, ℤ/N is a product of base‑p digits, a row with modulus m fixes the first v_p(m) digits on each p, and each digit has p−1 "slots".

[...]

## 1. Öztürk Question 10.4 (MIN ⇒ IRR?)

### 1.1 Kernel-checked
`Ozturk104.lean` (blob `a091739d…`, identical to the working copy) was compiled with Lean 4.33.1 and Mathlib from `D:\open-math-agents\.oma\formal-conjectures`, using `lake env lean` (2 min 10 s, exit 0, no errors, no `sorry`). `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `minimal_big`, `covers_small` and `counterexample`, which matches `Ozturk104.axioms.txt`. There is no `Lean.ofReduceBool`: the file uses `decide +kernel`.

*What the theorem says* (read against the definitions): `big` is a list of 11 rows with pairwise distinct moduli > 1. It covers ℤ, every row has a private witness, and `small` uses 9 of those moduli with *new* residues and still covers ℤ. `Hit` is `z % d = a` in ℤ, `Covers` is ∀ z : ℤ, and `Proper S B` means S's moduli are a subset of B's that misses at least one of them. So the Lean statement is exactly "MIN but not IRR at k=11". The reduction from ℤ to ℤ/144 is proved (`sound`), not assumed. Lean covers only this instance. The k ≤ 10 exclusion and the propagation are below.

### 1.2 Re-derived by hand
* **Digit-matching lemma.** In a minimal cover, every nonempty set J of digits is tested by ≥ w(J)+1 rows. I re-derived this. Take J inclusion-minimal with |R(J)| ≤ w(J). Hall's condition holds for R(J) against the slots of J. For a subfamily V testing only T ⊊ J, the rows R(J∖T) are disjoint from V and number > w(J∖T), so |V| < w(T). Each digit of J then has ≤ p−1 forbidden values, so pick an avoided value on each. The rows outside R(J) ignore J, so they cover alone, contradicting minimality. J = all digits gives Simpson/Jenkin–Simpson: k ≥ F(N)+1. A single digit (p, v_p(N)) gives the "p multiples of p^a" condition.
* **Equality ⇒ IRR.** If k = F(N)+1 and D is MIN, then deleting any row still lets every slot set Σ (with support J) see ≥ w(J) ≥ |Σ| rows, so all F(N) slots are perfectly matched to the remaining rows. Restricting this matching to any proper S shows |S| ≤ F(lcm S). A covering proper subset could be thinned to a minimal cover S′ with |S′| ≥ F(lcm S′)+1. Contradiction. Correct. Pickhardt's proof claim on erdosproblems.com states the same Simpson-based sufficient criterion.
* **Consequence.** A separating example at size k needs F(N) ≤ k−2. For k ≤ 10 that means F ≤ 8, so only primes 2, 3, 5, 7 can occur, and N ≤ 2^F because p ≤ 2^{p−1}.
* **Delta step.** D ↦ {2} ∪ 2D with residues (0 mod 2) and (2a+1 mod 2m). Moduli stay distinct, private points map x ↦ 2x+1 (plus 0 for the new row), and a proper covering subfamily S maps to {2} ∪ 2S. So MIN∧¬IRR propagates from 11 to every k ≥ 11. Correct.
* **The k=11 example by hand.** The first nine rows (2, 3, 8, 9, 12, 18, 24, 36, 72) miss only 67 mod 72. Its two lifts 67 and 139 mod 144 are taken by (3 mod 16) and (139 mod 144), and 16 is a new prime-power level. Swapping the residues 13 and 31 on 36 and 72 makes the nine rows cover alone. Re-checked numerically too.

### 1.3 Independently recomputed (`check_104.py`, `common.py`, log `check_104.log`)
This is my own code and a different algorithm from both of Astra's. It is a **point-driven** search: take the least uncovered point x, branch on which unused modulus covers it (its residue is forced to x mod m), and use canonical tie-breaking. Astra's searches are row-ordered with translation pinning. Coverability of subsets is decided by a memoised point-driven search. **No support filter is used.**

* The example is verified over ℤ/144, with a negative control: the original residues leave {67, 139} uncovered. Delta images at sizes 12–15 were checked directly (MIN, plus a covering proper subset).
* Exhaustive search over all D with k ≤ 10 and F(lcm D) ≤ k−2:

| k | candidate sets | MIN | MIN but reducible |
|---|---|---|---|
| ≤6 | 0 | 0 | 0 |
| 7 | 1 | 0 | 0 |
| 8 | 10 | 0 | 0 |
| 9 | 110 | 2 | 0 |
| 10 | 1309 | 28 | 0 |

  The candidate counts and MIN counts (2 at N=72, 28 at N=144) match `ozturk_104.log` and `audit_104.log` exactly. For each MIN set, every (k−1)-subset is non-coverable.
* An empirical test of the equality lemma (F = k−1, k ≤ 8) finds 1, 4, 15 and 65 MIN sets, none reducible.
* Positive control: at k=11, N=144 the same pipeline flags the example's modulus set as MIN and reducible, via a 10-subset. 11 random other 11-subsets of divisors of 144 are not MIN. Run time is 342 s.

### 1.4 Rerun
`ozturk_104.py` and `audit_104.py` reproduce their logs line for line.

**Verdict 10.4: correct.** The k ≤ 10 boundary is sharp. Öztürk's Prop 9.2 already gives agreement up to k ≤ 9. New here are the k=10 case and the explicit counterexamples for k ≥ 11.

## 2. Öztürk Question 10.2 (generalised decomposition)

### 2.1 Re-derived by hand
* **The move.** It replaces e by the moduli u·e_u·h_i with residues a + e·b_i. For x = a + e t one has x ≡ a + e b_i (mod u e_u h_i) ⇔ E′(t−b_i) ≡ 0 (mod u), where E = h_i E′ and gcd(E′,u) = 1, so t ≡ b_i (mod u). Hence the new rows cover the removed class (each one is a *coarser* class in the E-part). Correct.
* **The 8-set.** The set is {2,3,6,8,9,12,18,72} with residues (0,0,1,1,2,11,5,53). Irreducibility: any covering proper subset thins to a minimal cover with lcm L | 72 and at least F(L)+1 moduli dividing L. Astra's table shows #{m ∈ D : m | L} ≤ F(L) for every L | 72 with L < 72, and at L=72 a proper subset has ≤ 7 = F(72) moduli. Correct.
* **The split.** Here e=18, u=2, e_u=2, E=9, h=(1,9), giving the new rows 1 mod 4 and 23 mod 36. Then {0 mod 2, 0 mod 3, 1 mod 4, 1 mod 6, 11 mod 12} covers: odd residues mod 12 are 1,5,9 ← mod 4; 3,9 ← mod 3; 7 ← mod 6; 11 ← mod 12. So the new set is reducible.
* **Delta.** It preserves IRR. If 2 is in the covering subset, the other parity forces all of D; if 2 is absent, the two parity classes would need two disjoint copies of D. It preserves reducibility, and for u=2 it commutes with the split (the residue (2a+1) + 2e·b_i). Correct, so there are counterexamples at every size ≥ 8.
* **gcd(u,N/e)=1 suffices.** Then v_p(N) = v_p(e_u) for p | u, so gcd(u e_u h_i, N) = e_u h_i. Each new modulus is fresh, the new lcm is uN, and each new row hits at most one of the u lifts x + jN, because N/(e_u h_i) is a unit mod u. A covering subfamily: its old rows miss some point (they form a proper subset of D). Each missed point needs u distinct new rows, so all u are present and each covers exactly one lift. The row u·e then forces every missed point into a single class mod e, so old rows + (e, that class) cover, and IRR of D forces all old rows. Correct. This strictly generalises Theorem 5.1 as Astra quotes it.

### 2.2 Independently recomputed (`check_102.py`, log `check_102.log`)
* The 8-set's irreducibility is decided **by brute force** (all 7-subsets are non-coverable). The split result is reducible. Delta images at sizes 9 and 10 are irreducible and their splits reducible.
* For starting size ≤ 7 I took **all** sets with F(lcm) ≤ 6 (Simpson, hand-proved) and decided irreducibility directly. That gives 20 irreducible sets (sizes 5/6/7: 1/4/15). I then applied **every** split (all e, all u ≥ 2, all label sets h, including gcd(u,N/e)=1, so Part 2 is *not* used as a filter), kept those with pairwise distinct moduli, and decided irreducibility of the result.
  * **Outcome:** 1918 split moves with pairwise distinct moduli, **0 non-irreducible results**.
  * All 1918 happen to have gcd(u,N/e)=1. Any split with gcd(u,N/e) > 1 of an irreducible set of size ≤ 7 produces a repeated modulus. So the ≤ 7 claim also follows from Part 2 plus distinctness, which is consistent with Astra's filter.
  * Irreducibility of the 1918 results was decided by the sufficient Simpson certificate (`common.simpson_certificate`: for every r, D∖r matches into the digit slots, which is equivalent to |S| ≤ F(lcm S) for every proper S). That criterion is proved in §1.2.
  * The certificate was cross-validated against brute force on 27 small results.
  * The 20 starting sets and the 8-set family were decided by pure brute force.
* Astra's three surviving N=48 candidates are confirmed not irreducible.

### 2.3 Rerun
`ozturk_102.py` reproduces its log.

**Verdict 10.2: correct**, subject to caveat 1 on what 10.2 asks.

[...]

## 7. Addendum for issues #37 (10.4) and #38 (10.2), requested by the lead session

### 7.1 Question 10.4

**Correctness: correct.**
- *The Lean file was rebuilt* (§1.1). Its definitions match the question. `Minimal` means "covers, and every row has a z hit by no other row", which is equivalent to "no single congruence can be deleted", Öztürk's p.1 definition of a minimal covering system. `Valid` enforces distinct moduli > 1, so the 11-row list is a modulus *set*. `Proper S B` plus `Valid S` says that S's moduli form a proper subset of B's, and `Covers S` uses residues chosen freely for S. So "¬IRR" is captured with arbitrary reassignment. The ℤ → ℤ/144 reduction is a proved lemma (`sound`), not an assumption. The statement is existential (∃ B S …), which is exactly what a counterexample needs. One minor point: rows carry a witness field `w`, which `small` sets to 0 and which is used only by `minimal_big`. It is harmless.
- *The shared reduction F(N) ≤ k−2.* This rests on two hand-proved lemmas (§1.2): the digit-matching lemma and the equality lemma. I re-derived both and checked the Hall step in each direction. The digit lemma needs J chosen inclusion-minimal, and the case split T = J versus T ⊊ J is exactly right. The equality lemma's Hall application is over slot sets, and it uses that a slot set Σ supported on J sees ≥ |R(J)|−1 ≥ w(J) rows.
- *A search that does not use the equality lemma* (`check_104_nolemma.py`). It covers all sets with F(N) ≤ k−1, the bare Simpson bound (Simpson 1985, a published theorem I also re-derived).
  * For k ≤ 9 it decides MIN for every set (point-driven) and reducibility by brute force over all (k−1)-subsets. At k=9 there are 2827 sets and 318 MIN sets (316 at equality), none reducible (`check_104_nolemma_k2to9.log`).
  * For k=10 there are 28,457 sets. It first tests whether some 9-subset covers, using a second, row-ordered coverability algorithm (`coverable_fast`, cross-checked against the point-driven one on 120 instances, 0 disagreements). Only for the 6,826 reducible sets does it decide MIN, after the elementary top-power test (if p^a ‖ N then ≥ p moduli are divisible by p^a; proof in `top_power_ok`, independent of the F ≤ k−2 reduction). Result: **none of the 6,826 reducible sets is MIN** (`check_104_nolemma_fast.log`, 347 s).
  * This removes the dependence on the equality lemma entirely. Only Simpson's inequality is still needed, to make the search finite.
- *Astra's two enumeration strategies (read).*
  - `ozturk_104`: row order with translation pinning a ∈ [0, gcd(L,m)). This is valid: translating by a multiple of L fixes earlier rows and permutes the residues at m within classes mod gcd(L,m), and later rows are re-searched. Its pruning rules (|left| ≥ remaining rows, capacity, private sets non-empty) are all sound. Its support filter is the single-digit case of the lemma.
  - `audit_104`: pins only the first residue and prunes a row if it adds no new point or if some earlier row's points are now all multiply covered. Both prunings are sound.
  - Both strategies share the N ≤ 2^{k−2} bound (from p ≤ 2^{p−1}), which is correct.
  - My strategy (point-driven, canonical tie-break) is a third, different one, and all three agree on 110/2 and 1309/28.
- *The extension to every k ≥ 11* (doubling) was re-derived (§1.2) and computed through k = 15.

**Priority.**
- erdosproblems.com/1189 says only "not necessarily vice versa", with no example. None of its 7 comments or its single proof claim gives a MIN-not-IRR set. Adenwalla (17 Apr 2026) asks a related but different question.
- Öztürk p.1 says the notions are "related in one direction only (Lemma 2.1)". A web-search summary of the preprint says coincidence is shown through k ≤ 9 (Prop 9.2) and asked in general. Neither shows an example.
- I found no earlier explicit counterexample, and certainly no threshold. Novelty therefore splits in two:
  - (i) Existence of a separating set. This is new as far as I can see, but it is the kind of fact a specialist may know; the problem page's wording suggests the editors expected it.
  - (ii) The exact threshold k = 11, with coincidence through 10. This extends Öztürk's ≤ 9 by one size and is clearly new relative to the sources I could read.

**Limits.**
- p.13 was not read, so the exact wording of 10.4 is unverified. ResearchGate offers only a PDF *download*, which needs the user's approval.
- Prop 9.2 is known to me only via Astra and a search summary.
- The finite search is not formalised in Lean.
- Simpson's inequality is used (by me as well) to make every search finite.

### 7.2 Question 10.2

**Correctness: correct for the split as Astra defines it.**
- *Hypotheses of the example.* e = 18 ∈ D, u = 2, e_u = 2 (the 2-part of 18), E = 9, h = (1, 9) with h_1 = 1 and h_u = E, and b = (0, 1). The new moduli are u·e_u·h_i = 4 and 36. Neither is in D = {2,3,6,8,9,12,18,72}, so the result {2,3,4,6,8,9,12,36,72} has 9 distinct moduli. The residues are 5 mod 4 = 1 and 5+18 = 23 mod 36. Covering check: x = 5+18t, with t even ⇒ x ≡ 1 (mod 4) and t odd ⇒ x ≡ 23 (mod 36).
- *Irreducibility of the 8-row input at period 72.* Brute force: every 7-subset is non-coverable under all residues. There is also a hand proof via the divisor table.
- *The threshold k = 8 with distinct outputs.* All 20 irreducible sets of size ≤ 7 and all 1918 distinct-output splits were checked, with 0 failures.
- *All larger k.* Doubling preserves IRR and reducibility and commutes with the u = 2 split (hand proof). Computed at sizes 9 and 10.
- *The positive case gcd(u,N/e) = 1.* Hand proof (§2.1), and all 1918 small splits fall in this case and stay IRR.

**Priority.** Nothing on 10.2 appears in any source I could reach. The decisive open point is the *wording*. Astra's "generalised decomposition" (with e_u) is their own reading of what 10.2 asks. If 10.2 instead asks about the Theorem 5.1 move literally (new moduli u·h_i, h_u = e) without gcd(u,N) = 1, then for u | N that move need not even cover the removed class, and the question would be different. **This must be checked on p.13 before 10.2 is claimed as answered.**

**Limits.** p.13 is unread. No Lean. The size-≤ 7 search decides the 1918 split results with the Simpson certificate (cross-checked by brute force on 27 cases), not by brute force on every one.

[...]

## 8. Extended claims (commits `22bbeb8` nine/, `1026dcf` split/, `564c1da` Ozturk/), second addendum from the lead

*Added 13 December 2026. Kept separate from §§1–7. Material: `reviews/2026-12-13/erdos1189/Ozturk/` at `564c1da` (README.md, Proof.md, spectrum.py, audit_spectrum.py, binary.py, audit_binary.py, split_family.py, ozturk_102.py, ozturk_104.py, replay.py, Ozturk104.lean, SplitCore.lean, kernel.log and the logs), `reviews/2026-12-12/erdos1189/nine/` at `22bbeb8` (Nine.py, audit_nine.py and logs), and `reviews/2026-12-12/erdos1189/split/` at `1026dcf`. All 21 files of Ozturk/ match their git blobs (filtered `git hash-object` equals the blob id). The three split/ files are byte-identical, after CRLF normalisation, to Proof.md, SplitCore.lean and split_family.py in Ozturk/. `Ozturk104.lean` has the same blob `a091739d…` as the file kernel-checked in §1.1.*

### 8.0 Verdict table

| Claim | Correct? | Read | Re-derived | Independently recomputed | Rerun | Kernel |
|---|---|---|---|---|---|---|
| **10.4 deletion bound** (nine/): after reassignment a covering proper subset has ≥ 9 moduli; 9 is attained for every k ≥ 11, so max deletions = k − 9 | **Yes** | ✓ | Hall/digit lemma, hole reduction, CRT lifting of private points (both Nine.py's binary-row tower and spectrum.py's period lifting) | `check_spectrum.py` A (no top-power filter, different hole handling), B, `check_witnesses.py` | Nine.py, audit_nine.py identical to logs | — |
| **10.4 spectrum**: ρ ∈ {k} for 5 ≤ k ≤ 10, {9,11} at k=11, {9,…,k} for k ≥ 12; exactly six separating sets at 11; exactly five 9-cores, 72-cores at every k ≥ 11 only, 144-cores at every k ≥ 13 only | **Yes** | ✓ | F(N/L) ≤ t−1, period lifting, ρ(δM)=ρ(M)+1, k=12 seed argument | `check_spectrum.py` A–D, `check_witnesses.py` | spectrum, audit_spectrum identical | — |
| **10.2 universal classification**: for fixed (u, w=N/e) a split is guaranteed to preserve IRR iff g=gcd(u,w)=1; for g>1 counterexamples at every large k with bounded survivors and exactly u/g new rows | **Yes** | ✓ | Projection bound u/g; sufficiency for g=1; the whole g>1 construction (digit families, freshness by valuations, the congruence, size bookkeeping) | Only the arithmetic step is machine-checked (`SplitCore.lean`); the construction has huge periods, which I did not scan | split_family identical | `SplitCore.hit` |
| **10.2 five survivors for every k ≥ 8** | **Yes** | ✓ | Digit family + parity argument for "no cover with ≤ 4 distinct moduli" | `check_binary.py` part 3, k=8..16 | split_family (k=8..300) | — |
| **10.2 binary joint ranges**: k=5..7 only (k+1,k+1); the k=8 list; for k ≥ 9 every diagonal (r,r), 5 ≤ r ≤ k+1; the full lists for k=9 and 10 | **Yes** | ✓ | Reduction to MIN containment, δ commutes with the binary split and raises k, r, s by one | `check_binary.py` parts 1–2: exhaustive k=5..10 with my own MIN catalogue, cover enumeration and exact set cover; all printed witnesses rechecked with no catalogue | binary, audit_binary identical | — |
| **10.2 slice r=5, e even**: s ∈ {5,k} for 8 ≤ k ≤ 11, s ∈ {5,k−2,k} for k ≥ 12 | **Yes** | ✓ | The full case analysis (see §8.3), including the k ≤ 11 exclusion of k−2 | `check_binary.py` part 3: both families for k=8..16 give exactly the predicted s values | binary | — |

**No mathematical error found.** One bug of my own was found and fixed. My first exhaustive binary run built the catalogue for r from MIN sets of size < k only. It therefore missed (9,9) at k=9, where the output contains an IRR 9-subset. With sizes ≤ k it agrees exactly with Astra. The direct witness check in part 2 had already confirmed (9,9).

### 8.1 Kernel checks (rerun here, `lean2/kernel_rerun.log`)
`lake env lean -j1` from `D:\open-math-agents\.oma\formal-conjectures` (Lean 4.33.1, commit 819816b2…), on copies of the blobs:
* `Ozturk104.minimal_big`, `covers_small`, `counterexample` each depend on [propext, Classical.choice, Quot.sound].
* `SplitCore.hit` depends on [propext, Quot.sound].
Both exit 0, matching Astra's `kernel.log`.

*Statement fidelity of `SplitCore.hit`.* Given g | u, g | w, 1 < g, IsCoprime m u and labels i | B for 0 ≤ i < u−1, it proves: for every z there is i with 0 ≤ i < u−1 and g | i such that w·D·B·z ≡ m·D·B·i (mod u·D·labels i). With h = wDB, e = ℓ^n·DB (m = ℓ^n) and the residue of e equal to 0, this is exactly "hz is hit by new row i (residue e·i mod uDH_i) and that row is not the last one". It does not formalise the construction or irreducibility, as its header says.

### 8.2 Question 10.4: deletion bound and spectrum

**Re-derived.**
1. *Hole reduction.* Let S be a covering subset with |S| = ρ(M) < |M|. Every row of a cover of S is private (else |S| is not minimal), so S is MIN; hence F(lcm S) ≤ |S|−1 and the top-power condition hold. The MIN witness of M, restricted to S, keeps private points and leaves a private point of a discarded row uncovered.
2. *Height bound F(N/L) ≤ t−1.* The digits above v_p(L) carry F(N/L) slots and are tested only by the t discarded rows. The digit lemma gives t ≥ |R(J)| ≥ F(N/L)+1. This is valid for any S ⊆ M, thinned or not, as Astra notes. For t = 1, 2, 3 the multiplier is in {1}, {1,2}, {1,2,3,4}.
3. *Translation pinning* (shared by spectrum.py and my `min_fast`), re-derived as in §7.1.
4. *Period lifting* (spectrum.py §3): replace a mod N by a mod 2^{v+1} and a+N mod 2N. Freshness, private points for both lifts, and survival of old private points are all fine. It needs a private residue a mod N, which holds because the period row's only class is a, and N must have an odd prime. Nine.py's binary-row tower (67+2^{j+2} mod 2^{j+3}, then 67 mod 72·2^{t−1}) is a second valid route; I checked its v_2(z) bookkeeping and its CRT lift of old private points by hand.
5. *ρ(δM)=ρ(M)+1.* The upper bound is direct. For the lower bound: with 2 present, the other parity rescales to a cover of D; without 2, the parities need disjoint covers.
6. *Realisations.* ρ = k comes from δ^{k−5}{2,3,4,6,12}. ρ = 9 from lifting the five witnesses. ρ = r for 10 ≤ r ≤ k−2 from δ^{r−9} of a size k−r+9 ≥ 11 example. ρ = k−1 from δ^{k−12} of the k=12 seed. This covers 9..k for k ≥ 12. At k = 11, ρ = 10 is excluded by the scan.

**Challenges raised by the lead.**
- *F(N/L) bound.* Correct and used only as stated: it bounds supersets of a fixed core, and the core size 9 comes from the hole search, not from this bound.
- *Size-12 seed.* Recomputed with my own code: MIN witness, the 11-row cover, and none of the 66 ten-subsets coverable (`check_spectrum.py` D). ρ = 11 also needs ρ ≠ 9 and ρ ≠ 10 by other routes; a 10-subset failing to cover settles both.
- *Digit-tree symmetry* (audit_spectrum.py). I did not use it. My searches use plain gcd translation pinning, or the hole at 0 with no pinning beyond the units on the first row. They agree with every count it produces.

**Independently recomputed** (`check_spectrum.py`, log `check_spectrum.log`, 166 s, PASS; imports nothing from Astra).
- **A.** For all k-sets with F(lcm) ≤ k−1 and **no** top-power filter (1, 7, 44, 330, 2827 sets for k = 5..9), MIN counts are 1, 4, 15, 65, 318. Sets that also have a private+hole assignment: **0 for k ≤ 8 and exactly the five cores at 9**. The hole search translates the hole to 0 (residues 1..d−1), reduces only the first row by units, and has no translation pinning, so it differs from Astra's search. Each positive comes with an explicit witness, verified pointwise. My new pinned MIN search `min_fast` agrees with the point-driven `min_cover` on all 3209 sets.
- **C.** 928 supersets of the cores (t = 1 for the 72-cores; t = 1, 2, 3 with all admissible multipliers for the 144-cores): none MIN. The top-power test is used as a filter.
- **B.** k = 11, F ≤ 9, top powers: 11622 sets, 306 MIN, **exactly six** with a covering 10-subset (coverable_fast). They are the 72-cores plus two of {16,48,144}, each MIN (rechecked by min_cover) with no covering 8-subset, so ρ = 9.
- **D.** The seed (above). δ of one 11-separating set is MIN with ρ = 10 (no covering 9-subset).
- `check_witnesses.py`: the 11-row and 13-row witnesses for all five cores are MIN pointwise. Four successive period liftings stay MIN and keep the core (sizes 11–14, resp. 13–16).

**Rerun:** Nine.py, audit_nine.py, spectrum.py, audit_spectrum.py, ozturk_104.py all print exactly their committed logs (`rerun_564.log`, `astra564/`).

**Limits.** Prime support {2,3,5,7} (and N ≤ 2^{k−1}) comes from the Simpson bound, which is used everywhere. Nothing beyond the k=11 example is in Lean.

**Priority.** Same sources as §7.1. Nothing on ρ, deletion counts or the spectrum appears in any source I could read (erdosproblems 1189 and its comments, erdosproblems.ai claims, Öztürk p.1). README says the small MIN counts agree with Öztürk's reported figures; I could not check that (p.13 and §9 unread).

### 8.3 Question 10.2: classification, five survivors, binary ranges

**Re-derived (Proof.md, binary.py docstring).**
- *Projection bound.* gcd(uDH_i, N) = g·DH_i because E/H_i is prime to u, so the step N has order u/g mod uDH_i. Each new row meets ≤ g of the u lifts, and the surviving old rows miss a residue by irreducibility, so ≥ u/g new rows are needed. For g = 1 the ue row pins all missed residues into one class mod e, so restoring e gives a cover and irreducibility forces all old rows. This matches the note's earlier proof.
- *Digit families* (Proof.md "A digit construction"): coverage by induction on the first nonzero digit. Under reassignment each row of a step meets ≤ 1 lift of each missed residue (p^j ∤ iP). Counts are non-decreasing, ≥ 2 after a deletion, and the final-step condition lcm(p^{j−1}d_t) = P forces a unique missed residue. (k = 1+F(N) holds too, but the equality lemma would additionally need private points for every row, which I did not prove in general; for the instances in `check_binary.py` part 3 they were checked pointwise.)
- *g > 1 construction.*
  - Integrality of D and B; q^K | B; v_p(D) > v_p(L).
  - Availability of labels in both passes (first-pass labels t < p have v_{p'}(t) ≤ v_{p'}(L)).
  - Distinctness of the r-step labels T, A, q^i and DB.
  - Freshness of new rows: their u-valuations exceed v_p(L); their q-valuation is 0 or ≥ u+1, versus [1,u−1] in pass 2; the last row r^n·uDB differs from r^n·{T, A, q^i}.
  - The congruence, as in SplitCore; g | i excludes i = u−1.
  - k = F(L^K)+a+n(r−1)+1, onto every k ≥ F(L^K)+r.
- *Five survivors.* The four rows 2,3,6,12 of the digit family miss only 0 mod 12, so 0 mod 4 completes them. Freshness of 4 and 4·3^n needs s ≥ 3 and n ≥ 2. The "≤ 4 distinct moduli never cover" parity argument is correct.
- *Binary reduction to MIN containment* (k ≤ 10, where IRR = MIN by §§1, 7). A smallest covering subset is MIN, so r is the least size of a catalogued MIN set inside the output. Both b are tried, and this absorbs the representative of a mod e under translation.
- *δ and the binary split commute*; δ raises k, r and s by one (row 0 mod 2 is compulsory for s; the parity argument handles r). Diagonals: δ^{k−9} of the k=9 diagonals gives r ≥ k−4, and δ^j of (5,5) at size k−j gives r ≤ k−3.
- *Slice r = 5, e even.* The lead asked whether the ternary rows are necessary; this is the point to check. Steps:
  - The core {2,3,4,6,12} must use the new 4 (2A=4), with 2,3,6,12 old.
  - Private points force rows 3, 6, 12 onto distinct ternary values on the parity class opposite to row 2, leaving one cell (B,T) mod 12 for all extras.
  - If the new 4 lands on B, s = 5.
  - If it lands on C:
    - 2e agrees with e on B, all extras and row 2 are compulsory, and (C,T) needs 4 or 12.
    - Dropping row 3 or row 6 is possible only if every extra is prime to 3 (move that row to T and 12 to (C,L): an extra divisible by 3 would lose its private point).
    - Conversely, extras prime to 3 cover all of B by CRT.
    - So s ∈ {k−2, k}, and **s = k−1 never occurs**.
  - Exclusion at k ≤ 11: v_3(N) = 1, M ∈ {5,7}, the top prime needs M multiples M·2^j, and for 5 this would force 20 ∈ D, contradicting the freshness of 2e = 20.
  - The k ≥ 12 family (labels 1,2,8,16,2^a at the prime 5; k = 1+F(N)) realises k−2. Its last step does **not** satisfy the digit-family lcm condition (the labels have lcm 2^a, the previous period is 2^a·3), so irreducibility needs binary.py's separate argument.
    - That argument: row 2 and rows 3, 6, 12 leave at least one class mod 4 with a missed point, at least two after a deletion.
    - Binary levels keep at least one lift of each missed residue, and a deletion there doubles them.
    - All five 5d rows are forced, and the 5·2^a row forces the missed residues to agree mod 2^a.
    - I re-derived it and wrote it into the note. My first draft of the note had wrongly cited the digit-family lemma here; that is now corrected.
  - So, answering the lead: **both ternary rows are droppable exactly when every extra is prime to 3, which first happens at k=12; otherwise both are necessary.**

**Independently recomputed** (`check_binary.py`; parts 2–3 in `check_binary_parts23.log`, part 1 in `check_binary.log`, PASS; imports from Astra: none).
- **Part 1** (exhaustive, k = 5..10). MIN catalogue: own enumeration with top powers, decided by `min_fast`; MIN counts 1, 4, 15, 65, 318, 2102. Reducible moves: 0, 0, 0, 5, 62, 662. 12160 covering assignments enumerated at k = 10. s is an exact minimum set cover (iterative deepening on the least uncovered point). **The joint lists equal binary.py's for every k = 5..10.**
- **Part 2.** All 16 off-diagonal and diagonal witnesses of binary.log were recomputed with r from coverable_fast over all subsets and no catalogue. The six (k+1,k+1) outputs are MIN with no covering k-subset.
- **Part 3.** Digit family k = 8..16: input MIN pointwise with k = 1+F(N); outputs distinct and fresh; s over the two b equals {5,k}. Five-row family k = 12..16: s = {5,k−2}.

**Rerun:** split_family.py (five survivors k = 8..300, 72 fixed-pair instances, 19 full period scans), binary.py, audit_binary.py and ozturk_102.py are identical to their logs.

**Limits.**
- The g > 1 construction is verified by proof plus Lean for the arithmetic step, and Astra's small-period scans; I did not scan any of its instances myself (periods of order L^K).
- Off-diagonal binary pairs for k ≥ 11 outside the slice are not classified; Astra says so too.
- The wording of 10.2 on p.13 is still unread (§7.2). README's phrase "Öztürk's endpoint convention" (H_0 = 1, H_{u−1} = E) matches the move used throughout, but I could not compare it with the source.

**Priority.** Nothing on generalised or binary splits in any accessible source. The g = 1 sufficiency weakens Öztürk's Theorem 5.1 hypothesis (as reported by Astra; not checked against the source).

### 8.4 Files added for §8
* `check_spectrum.py` / `.log`: 10.4 parts A–E (adds `min_fast`).
* `check_witnesses.py` / `.log`: pointwise witnesses and period lifting.
* `check_binary.py`, `check_binary.log` (part 1), `check_binary_parts23.log` (parts 2–3).
* `rerun_564.py` / `.log`, `astra564/`: blob copies of Astra's scripts with committed logs; `audit_nine.out` from an in-place run (no files written in the reviewed tree).
* `lean2/`: copies of both Lean files and `kernel_rerun.log`.

### 8.5 Note
`papers/ozturk-note/main.tex` now contains:
- Theorem `thm:spectrum` (the full ρ spectrum, the six sets, the five cores and their embedding sizes) with its proof (Lemmas *Holes*, *Heights*, *Lifting the period*, ρ∘δ, and Proposition *Finite computations*).
- Theorem `thm:split` (the 10.2 classification for fixed (u,w), the g>1 construction, the 8-set example, nothing at k ≤ 7).
- Theorem `thm:binary` (binary ranges, the table for k = 9, 10, and the slice), with the digit-family lemma.

Only items marked correct above are stated. The unclassified off-diagonal pairs for k ≥ 11 are explicitly left open. TeX is not installed; the source was checked for balanced braces and environments, refs, cites and `$` parity.
