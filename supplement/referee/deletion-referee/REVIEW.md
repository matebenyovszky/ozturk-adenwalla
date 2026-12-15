# Referee report: Codex's deletion theorem and block lemma (commit 36530e9, issue #39)

Referee: Claude (claude-opus-5-5), independent and adversarial pass, 13-14 Dec 2026.
Scope: `reviews/2026-12-13/ozturk-merge/deletion.tex`, `deletion.py`, `witness.py`, `Priority.md`
at 36530e9; the two Codex comments in issue #39 (21:56 and 22:07 UTC). Nothing was committed,
pushed or posted. All referee code in this folder is new and does not import Codex's code. The only
exception is `codex_sets.json`, Codex's own output dumped by running its `deletion.py` in a scratch copy.

## Verdict

**No mathematical error found.** The block lemma, the k = 13 threshold and the
floor((k−9)/2) bound are correct. Whether this answers Adenwalla in *his* wording is unverified,
because the forum refuses automated access. Under the only non-trivial reading it is a negative
answer.

| claim | verdict | evidence |
|---|---|---|
| Block lemma, forward direction (M(D) → M(D'), g = 1) | **correct** | Hand proof §1(b). Brute force: 0 failures in 1894 checks with g = 1, h ∋ E (§2) |
| Block lemma, backward direction (every MIN subset of D' meeting B contains B and collapses) | **correct** | Hand proof §1(c). Same brute force |
| Lemma needs g = 1 and the `ue` row (h_u = E) | correct as stated. Hypotheses essential (**gap in exposition only**) | Controls: 28 of 32 g > 1 cases fail, 459 of 502 `E ∉ h` cases fail (§2). Proof text leaves 4 steps implicit (§1) |
| M(M11) = {M11, M11∖{72}, M11∖{16,144}} | **correct** | Own enumeration, filtered and unfiltered (§3) |
| Descendants: only proper MIN subsets omit blocks of sizes 1+2t and 2+s, so η = min(2+s, 1+2t) | **correct** | Lemma (hand). Direct enumeration of all subsets for (t,s) = (0,1), (1,0), (0,2), (1,1), (0,3), (2,0), (1,2), so k ≤ 15 (§3) |
| k = 13 witness D13 = C ∪ {16,144,27,54,216}: MIN, not IRR, no MIN 12-subset | **correct** | Own sieve certificate and own exhaustive check of all 13 deletions by two searches, independent of Codex code and of the lemma (§3) |
| η(D) ≥ floor((k−9)/2) for every k ≥ 13 | **correct** (lower bound, not sharp, e.g. k = 14 gives 3) | Arithmetic §8.2. Lemma |
| Cores: 0 for j ≤ 8, 5 at j = 9, 53 at j = 10 | **correct** | Own enumeration. Identical labelled list to Codex (§4) |
| k = 11: 6 sets, k = 12: 65 sets, each with ≥ 1 successful single deletion | **correct** | Own implementation. Identical labelled sets *and* deletion lists (§4) |
| Least size with η > 1 is 13 | **correct** | §4 (core route), plus a direct route without the core/height reduction: 0 failures among all MIN sets of size 11 (306) and 12 (4055) |
| Codex logs reproduce | **correct** | Byte-identical rerun of witness.py and deletion.py (§5) |
| "Negative answer to Adenwalla's one-deletion question" | **unverified wording**. Correct under reading (R1) | Forum 403. Paratelligent's paraphrase supports (R1). (R0) and (R2) are trivial (§6) |
| Priority (no earlier answer) | **unverified / provisional** | Paratelligent records the question unanswered (Remark 3.2). Öztürk does not address it. Forum after post 5550 unreadable (§7). Draft should also cite Paratelligent Rem. 3.2 |

## 1. Block lemma: hand derivation

Notation. `D` is any finite set of moduli > 1, `N = lcm D`, `e` is in `D`, `u >= 2`, `e = e_u E`
with `e_u` the `u`-primary part, `h_1, ..., h_u` distinct divisors of `E` with `h_u = E`. The block
is `B = {m_i = u e_u h_i}` and `D' = (D \ {e}) ∪ B`. Hypothesis: `gcd(u, N/e) = 1`.
`M(X)` is the family of subsets of `X` that admit a minimal covering assignment.

**(a) Freshness and the lift property.** For `p | u` the hypothesis gives `v_p(N) = v_p(e)`. So
`v_p(m_i) = v_p(u) + v_p(e) > v_p(N)` and `m_i ∤ N`. The `m_i` are distinct because the `h_i` are.
Further, `gcd(m_i, N) = e_u h_i` and `m_i / gcd(m_i, N) = u`. As `N / (e_u h_i)` is prime to `u`,
the points `x, x+N, ..., x+(u-1)N` are pairwise distinct modulo `m_i`. So one class modulo `m_i`
meets at most one of these `u` lifts. Every `m_i` divides `ue = m_u`.

**(b) Forward direction.** Let `T ∈ M(D)`. If `e ∉ T` then `T ⊆ D'` and nothing changes. If
`e ∈ T`, fix a minimal covering assignment, with `a` the residue on `e`, and use the split residues
`a + e b_i (mod m_i)` for a bijection `i -> b_i` onto `Z/u`. Work modulo `uN`.
- *Cover.* A point `x = a + et` lies in the `i`-th new class iff `t ≡ b_i (mod u)`, because
  `E/h_i` is prime to `u`. So the block covers the class `a mod e`. Points outside that class are
  covered by the old rows of `T`.
- *Private points of the new rows.* Take a private point `z` of the `e` row. Its lifts
  `z + jN = a + e(t_0 + jN/e)` have `t`-values running through all of `Z/u`, because `N/e` is
  prime to `u`. So new row `i` covers exactly the lift with `t ≡ b_i`, and no old row covers any
  lift. Each new row therefore has a private lift.
- *Private points of the old rows.* Take an old row `r` with private point `y`. Then `y ≢ a (mod e)`.
  The row modulo `ue` would need `y + jN ≡ a + e b_u (mod ue)`, which forces `y ≡ a (mod e)`. So it
  meets no lift of `y`. The other `u-1` new rows meet at most `u-1` of the `u` lifts. At least one
  lift remains private to `r`.

Hence `(T \ {e}) ∪ B ∈ M(D')`. This direction uses `h_u = E` (the `ue` row) and `gcd(u, N/e) = 1`.

**(c) Backward direction.** Let `T' ∈ M(D')` meet `B`, with a minimal covering assignment of
arbitrary residues. Put `O = T' \ B ⊆ D \ {e}`.
- *The whole block is used.* A new row has a private point, which `O` does not cover. So `O` misses
  some `x`, and since the moduli of `O` divide `N`, it misses all `u` lifts `x + jN`. By (a) each
  new row covers at most one lift, so `|T' ∩ B| >= u`, that is `B ⊆ T'`, and each new row covers
  exactly one lift of every hole of `O`.
- *All holes of `O` lie in one class.* Let `c' (mod ue)` be the residue of the `ue` row and put
  `c = c' mod e`. For every hole `x` of `O` the `ue` row covers some lift `x + jN`, which gives
  `x ≡ c (mod e)`.
- *The block covers the whole class `c mod e`.* For one hole `x`, the lifts `x + jN`, `j < u`,
  reduce modulo `ue` to all `u` residues of the class `x ≡ c (mod e)`, because `N/e` is prime to
  `u`. The new row covering lift `ℓ` contains the whole class `ℓ mod ue`, because its modulus
  divides `ue`. So the union of the block contains `c mod e`. Hence every private point of an old
  row lies outside `c mod e`.
- *Collapse.* Give `e` the residue `c`. Then `O ∪ {c mod e}` covers, since all holes of `O` lie
  in `c mod e`. Old private points stay private, by the previous step. Every hole `x` is private to
  the `e` row. So `O ∪ {e} ∈ M(D)`.

The map `T -> T` (when `e ∉ T`) and `T -> (T \ {e}) ∪ B` (when `e ∈ T`) is injective. It is
surjective by (c), the case `T' ∩ B = ∅` being trivial. It preserves and reflects inclusion.
**The lemma is correct as stated.**

*Points the text of `deletion.tex` leaves implicit (gap-level only):*
1. Why `O` misses a point at all (the new row's private point). The text writes "Its old rows
   alone miss some x" with no reason given.
2. That the `t`-values of the lifts run through `Z/u`. This is needed for the new rows' private
   points in the forward direction.
3. Freshness of `B` against `D \ {e}`. The proof derives it only implicitly from "quotient u".
4. The lemma needs `h_u = E`. It holds under "the split moduli of this section", but the
   brute-force controls (§2) show the bijection really fails without the `ue` row. A one-line remark
   would help.

## 2. Brute-force search for counterexamples, with negative controls

`lemma_bruteforce.py` computes `M(D)` and `M(D')` directly. It enumerates all subsets and decides
MIN with the point-driven search. It then compares `M(D')` with the predicted image of `M(D)`.
- **Test sets.** Random `D` of 4 to 8 divisors of `L ∈ {12, 18, 20, 24, 30, 36, 40, 48, 60, 72}`
  with `M(D) ≠ ∅`. Also four structured sets: Theorem split(3)'s set, `{2,3,4,6,12}`, the nine-core
  `C ∪ {72}`, and `M11`.
- **Splits.** Every `e`, `u ∈ {2, 3, 4}`, up to 6 random `h`-tuples per `(e, u)`, and `u·lcm(D) ≤ 720`
  for the small sets.
- **Seeds.** Two seeds: 154 and 304 sets (`lemma_bruteforce.log`, `lemma_bruteforce_seed2.log`).

| category | seed 1 | seed 2 |
|---|---|---|
| g = 1, `h ∋ E` (lemma hypotheses), `e` in some MIN member | 532 holds / 0 fail | 1125 holds / 0 fail |
| g = 1, `h ∋ E`, trivial (no MIN member contains `e`) | 82 / 0 | 155 / 0 |
| g = 1, `E ∉ h` (no `ue` row): control | 17 hold / **138 fail** | 26 hold / **321 fail** |
| g > 1: control | 2 hold / **7 fail** | 2 hold / **21 fail** |
| skipped: block collides with `D \ {e}` (only possible when g > 1) | 1168 | 2435 |

**No counterexample under the lemma's hypotheses.** The negative controls fail as theory predicts.
- **g > 1.** Theorem split(3)'s set `{2,3,6,8,9,12,18,72}` with `e = 18`, `u = 2` (`N/e = 4`) gives
  `D' = {2,3,4,6,8,9,12,36,72}`. `M(D')` gains five proper members not in the image, among them
  `{2,3,4,6,12}`, and the image of `D` itself is not MIN.
- **No `ue` row.** The same set with `e = 72`, `u = 2`, `h = (1, 3)` gives `D' = {..., 16, 48}`, with
  `g = 1`. The predicted full set `D'` is not MIN, and `{2,3,6,8,12,16,48}` is a new member. This
  confirms that `h_u = E` is essential to the lemma. It is part of the definition in the draft.

The bijection also held in every tested case with `E ∈ h` but `1 ∉ h` (g = 1). So `h_1 = 1` is
not needed.

## 3. MIN subsets of M11 and its split descendants (direct enumeration)

`m11_family.py` builds `D(t, s)` from `M11` by `t` ternary splits of the 72-descendant
(`u = 3`, `h = 1, 2, 8`) and `s` binary splits of the 144-descendant (`u = 2`, `h = 1, 9`). At every
step it asserts `gcd(u, N/e) = 1` and freshness. It then enumerates **all** subsets and decides
MIN with the point-driven search. Filters are density, Jenkin-Simpson `F(lcm T) ≤ |T|−1` and the
top-power condition. For `M11` I also reran all 2047 subsets with only the density filter.
- **Prediction check.** It compares the result with the lemma's prediction
  `{D, C ∪ B72, C ∪ {16} ∪ B144}`.
- **Single deletions, rechecked.** Every single deletion is also re-decided by the row-ordered search.
- **Certificates.** Each `D(t, s)` has a sieve-checked minimal assignment.

| (t, s) | k | lcm | #MIN subsets | proper MIN subsets omit | η | min(2+s, 1+2t) | successful single deletions |
|---|---|---|---|---|---|---|---|
| (0,0) | 11 | 144 | 3 | {72}; {16,144} | 1 | 1 | 72 |
| (0,1) | 12 | 288 | 3 | {72}; {16,32,288} | 1 | 1 | 72 |
| (1,0) | 13 | 432 | 3 | {16,144}; {27,54,216} | **2** | 2 | **none** |
| (0,2) | 13 | 576 | 3 | {72}; {16,32,64,576} | 1 | 1 | 72 |
| (1,1) | 14 | 864 | 3 | {16,32,288}; {27,54,216} | **3** | 3 | **none** |
| (0,3) | 14 | 1152 | 3 | {72}; {16,32,64,128,1152} | 1 | 1 | 72 |
| (2,0) | 15 | 1296 | 3 | {16,144}; {27,54,81,162,648} | **2** | 2 | **none** |
| (1,2) | 15 | 1728 | 3 | {27,54,216}; {16,32,64,576} | **3** | 3 | **none** |

**Conclusions.**
- **`M11` has exactly three MIN subsets:** `M11`, `M11 \ {72}` and `M11 \ {16, 144}`. This was found
  both filtered and unfiltered, and it matches Codex's `deletion.log` labels.
- **Every descendant matches the lemma's prediction exactly.**
- **The k = 13 witness.** `D13 = C ∪ {16, 144, 27, 54, 216}` is MIN and not IRR, and none of its 13
  single deletions is MIN. This is computed without the block lemma and without Codex's code. So
  `η(D13) = 2`. The k = 14 witness `D(1,1)` has `η = 3 = floor((14−9)/2) + 1`.

## 4. Extension step at sizes 11 and 12 (separate implementation)

`extension.py` is a separate implementation. It shares no code with `deletion.py` and uses its
own enumeration of periods, candidates, `q` and extras.
- **MIN test.** The primary test is the row-ordered search, in increasing order with translation
  pinning. This is the same standard symmetry idea as Codex's `translation`, written
  independently.
- **Cross-checks.**
  - Every MIN positive is re-decided by the point-driven search and certified by a sieve-checked
    minimal assignment.
  - Non-MIN verdicts are re-decided by the point-driven search for all j ≤ 9 and for a random
    sample at j = 10 (1561 sets).
  - Hole-test positives are certified by a sieve-checked assignment with all rows private and an
    uncovered point.
  - Every extension candidate and every single deletion at k = 11, 12 is decided by **both**
    searches, which agree.

| quantity | referee | Codex |
|---|---|---|
| k-sets with F ≤ k−1, k = 5..9 / MIN among them | 1, 7, 44, 330, 2827 / 1, 4, 15, 65, 318 | (draft Prop. finite(1); Öztürk Prop. 9.2) |
| j = 10: candidates / MIN | 28457 / 2102 | (draft Remark rem:checks: 28457; 2102 MIN sets of size 10) |
| cores (MIN + hole) by size j ≤ 8, 9, 10 | 0, **5**, **53** | 0, 5, 53 |
| size-9 cores | the five sets of Theorem spectrum | same |
| k = 11 distinct MIN supersets / min #successful deletions | **6** / 1 | 6 / 1 |
| k = 12 distinct MIN supersets / min #successful deletions | **65** / 1 | 65 / 1 |

`compare_codex.py` compares the labelled outputs (`compare_codex.log`). The 58 cores are
identical as labelled sets. The 6 and the 65 sets are identical, **and so are the lists of
successful single deletions for every set**. Histogram of the number of successful single
deletions: k = 11 {1: 4, 2: 2}; k = 12 {1: 38, 2: 21, 5: 2, 7: 4}.

**A further check that does not use the core/height reduction** (`direct.py`). I enumerated all
k-sets with `F(lcm) ≤ k−2` (Corollary cor:slack) satisfying the top-power condition. I decided MIN
for each, and for each MIN set I looked for a MIN (k−1)-subset. Where none exists, I decided
whether any (k−1)-subset covers (`cover_row`).
- **k = 11.** 11622 candidates, 306 MIN, 6 with a MIN 10-subset, **0 failures** (`direct11.log`).
  These are the six sets of Prop. finite(3), and the 11622 / 306 match the draft.
- **k = 12.** 169531 candidates, 4055 MIN, 98 with a MIN 11-subset, **0 failures**
  (`direct12.log`). The 65 sets of the extension step are among the 98 with identical deletion
  lists. The other 33 have ρ = 11, like `M12` of Prop. finite(4).

So "no MIN, non-IRR set of size ≤ 12 has η > 1" is confirmed by two different reductions. This
direct route depends only on Corollary cor:slack (refereed earlier), the top-power condition and
the two searches.

## 5. Codex's scripts rerun

I read both scripts first. They are standard library only, with no I/O except printing and no
network access. I extracted them with `git show 36530e9:...` into
`[local path redacted]` and ran
`python -B -W error witness.py` and `python -B -W error deletion.py` there.

`-I` was not used for these two runs, because `witness.py` does `from deletion import ...` and
`-I` removes the script directory from `sys.path`.
- **witness.py** ran in 0.3 s. Its output is byte-identical to `witness.log`: period 432, 13
  private points, all 13 single deletions excluded, PASS.
- **deletion.py** ran in 12.5 s. Its output is identical to `deletion.log`: seed families, cores
  0..0, 5, 53, then 6 and 65 sets, minimum 1 successful deletion in both methods, PASS.

I also called Codex's `first()` and `extend(..., translation)` from a separate driver in the
scratch folder (`dump_codex.py`, not stored here). This dumped its labelled cores, sets and
deletion lists to `codex_sets.json`, which `compare_codex.py` compares with mine.

`witness.py` reuses `translation` from `deletion.py`. Its "direct" check of k = 13 is
therefore not independent of the first search method. My `m11_family.py` supplies the
independent version.

## 6. Adenwalla's question: wording, reading, and whether this answers it

**The primary source could not be read.** Every automated request to erdosproblems.com returned
HTTP 403 (forum thread, `?embed=1` variant and problem page). I did not try to get around this. The
exact wording of post 5550 is therefore **unverified** by me.

**Secondary sources.**
- **Paratelligent/Pickhardt, Remark 3.2 (22 July 2026).** The preprint is fetched from the URL in
  the task, and I read the text extracted from it. It reports that Adenwalla, on the forum thread,
  asked, for a minimal but non-irreducible covering system, whether "one may always delete a
  modulus and still have a minimal covering system" on the remaining moduli. The quotation is of
  *Paratelligent's paraphrase* (p. 5), not of Adenwalla. Their ref. [5] dates the exchange to
  comments by Adenwalla and Nat Sothanaphan of 17 April 2026.
- **In-repo notes.** `astra-r2-273-review/literature.md` lists "Adenwalla and Woett (posts 5550
  to 5553)" as proving irreducibility of van Doorn's example. `astra-r2-ozturk-review/REVIEW.md`
  calls Adenwalla's question "related but different" from Problem 10.4. These two in-repo notes and
  Paratelligent name different co-commenters (Woett versus Sothanaphan). I cannot settle which is
  right.

**Readings.** Let `M` carry a minimal covering system and not be IRR.
- **(R0)** Keep the residues and delete one congruence. This never covers, because the deleted
  congruence's private point is lost. The question would be trivial, so it is not the intended reading.
- **(R1)** There is `m ∈ M` such that `M \ {m}` is MIN, with residues re-chosen and all
  `k−1` moduli used. This is Codex's reading ("a member of M(D) of size |D|−1"), and it matches
  Paratelligent's paraphrase ("on the remaining moduli").
- **(R2)** After deleting some `m`, some *subset* of `M \ {m}` carries a minimal covering system.
  This is always true: take `m` outside a covering proper subset and pass to a minimal subcover.
  So it is trivial.

Under (R1), `D13 = {2,3,8,9,12,16,18,24,27,36,54,144,216}` is a counterexample. I checked it
directly (§3), without using the block lemma or Codex's code. Sizes 11 and 12 admit no
counterexample (§4). So (R1) has a **negative answer, and 13 is the least size**. The answer to
(R1) does not depend on the forum wording beyond the paraphrase. Whether Adenwalla meant (R1) is
**unverified until a human reads post 5550**.

Paratelligent's own wording (some modulus is deleted, the residues are free, and a minimal covering
system lives on the remaining moduli) supports (R1). Their remark also states that their Lemma 3.1
makes the question unnecessary for their proof, whatever its answer. So in that source the question
is recorded but not answered.

**Caveats for the write-up.**
1. Make clear that a *non-minimal* cover can survive one deletion. Here `D13 \ {16}` covers, since
   it contains `C ∪ {27, 54, 216}`. Priority.md says this, but the abstract and the issue comment
   ("before the remaining moduli can carry a minimal cover") could be misread as "cover".
2. State (R1) explicitly in the theorem, as `η(D)`. The draft does this.
3. Cite Paratelligent Remark 3.2 as an earlier published record of the question (see §7).

## 7. Priority

- **Forum ([thread](https://www.erdosproblems.com/forum/thread/1189#post-5550)).** Not readable
  (HTTP 403). I cannot exclude that a later forum post already answers (R1). The in-repo
  literature notes of 12 Dec mention only the posts on irreducibility of van Doorn's example.
- **Paratelligent/Pickhardt ([pdf](https://paratelligent.com/research/papers/irreducible-covering-sets-a-solution-of-erds-problem-1189-N4zQ0x6W/pdf), 22 July 2026).**
  Remark 3.2 records the question and sidesteps it with Lemma 3.1, "whatever its answer". I found
  no MIN-versus-IRR example, no split move and no deletion count in its text. The text was searched
  for delet, reassign, minimal, split, Adenwalla, forum and private, and the relevant pages were read.
  **Consequence:** the draft cites only the forum. It should also cite Paratelligent Remark 3.2,
  both as a published record of the question and as evidence that the question was open as of
  22 July 2026.
- **Öztürk (local PDF, dated 2 Sept 2026).** Lemma 2.1 is "deletion reduction" for *IRR*: one
  deletion suffices to test irreducibility. Prop. 9.2 and Problem 10.4 concern MIN = IRR, and
  Problem 10.2 the split. There is no statement about deletions from MIN non-IRR sets and no
  reference to Adenwalla. The block lemma is new relative to Öztürk. It is a statement about
  *all* MIN subsets of an *arbitrary* set, which is different from his Theorem 5.1 (IRR in, IRR out,
  gcd(u,N)=1). His Problem 10.2 asks only about irreducibility.
- **The draft's own split theorem.** Theorem split(1) (g = 1: IRR in, IRR out) is the special case
  `M(D) = {D}` of the block lemma. The lemma's backward direction is a refinement of that proof
  ("contains at least u/g new congruences"), and it should be presented as a generalisation of
  Theorem split(1), not as an independent tool.
- **Web search.** Two searches on deletion and reassignment wording found nothing relevant. This
  is weak evidence. I did not repeat Codex's OpenAlex/Crossref/DataCite searches.
- **Verdict on priority.** I found no earlier answer to (R1) and no earlier block lemma. The novelty
  claim should stay provisional, as Priority.md already says, until a human reads the forum
  thread after post 5550.

## 8. Smaller remarks on `deletion.tex` / draft text

1. **Abstract** (draft.tex l. 42-45): "the smallest example ... in which no single deletion
   admits a minimal reassignment has thirteen moduli" is correct, given the restriction to MIN,
   non-IRR sets. Note that IRR sets trivially admit no successful deletion, so the restriction to
   non-IRR matters. "requiring at least floor((k-9)/2) simultaneous deletions" is correct.
2. **Theorem thm:deletion.** η is +∞ for IRR sets, and the theorem rightly restricts to non-IRR
   sets. For k = 14 the construction gives η = 3 > floor(5/2). The exact value is
   `max_t min(k−9−2t, 2t+1)` over `0 ≤ t ≤ (k−11)/2`. A remark could say that the bound is not
   claimed sharp.
3. **Proof of the theorem, finite part.** "A failure at either size has a smallest covering subset
   S of size j ≤ k−2, since such a subset is MIN" compresses the following argument. If ρ = k−1,
   a covering (k−1)-subset of minimum size is MIN (Lemma hole), so η = 1. Write this out.
4. **Lemma lem:block.** Add the four implicit steps listed in §1, and make the dependence on
   `h_u = E` explicit (§2 shows it is essential).
5. **witness.py** is described as testing "without invoking Lemma block". True, but it reuses
   the `translation` search of deletion.py. The text could say "with the first search method".
6. **Priority.md** says the six and 65 are "sets with a covering subset of size at most k−2, not
   counts of all MIN sets". Correct. At k = 11 the six coincide with the six non-IRR MIN sets of
   Prop. finite(3). At k = 12 the 65 are only those non-IRR sets with ρ ≤ 10.
7. **Issue comment 21:56** writes "with k=11+2t+s the only proper MIN subsets omit blocks of
   sizes 1+2t and 2+s". Correct (§3).

## 9. What I could not check

- The exact wording of Adenwalla's post 5550 and any later forum replies (HTTP 403). See §6.
- Whether any source outside the three named (forum, Öztürk, Paratelligent) answers (R1).
- The "tree" (digit-symmetry) method of deletion.py. I read its symmetry argument and found it
  plausible: matching common-prefix vectors give a digit-tree automorphism fixing earlier classes.
  I did not prove it in full. Its results agree with mine, so nothing depends on it.
- Lean or formal verification: none exists for this part.
- k ≥ 16 descendants were not enumerated directly. Those sizes rest on the (hand-checked)
  lemma alone.

## Files

All files are in `[local path redacted]`. Run them with
`python -B <script>` from this folder.
- `covlib.py`: decision procedures and certificate sieves.
  - Point-driven MIN search: most-constrained point, canonical tie-break, private-set pruning.
  - Row-ordered MIN and hole searches: increasing moduli, translation pinning, with witnesses.
  - Naive row search: only the first residue pinned.
  - Cover tests: point-driven and row-ordered with skips.
- `selftest.py` / `selftest.log`: 4000 random sets. Point, row and naive agree on MIN (3175 also
  checked naively), and on hole. Point and row cover tests agree on 3000 sets. Hole witnesses are
  sieve-verified.
- `lemma_bruteforce.py` / `lemma_bruteforce.log` / `lemma_bruteforce_seed2.log`: §2.
- `m11_family.py` / `m11_family.log`: §3.
- `extension.py` / `extension.log` / `extension_sets.json` / `extension_cores.json`: §4.
- `direct.py` / `direct11.log` / `direct12.log`: §4, direct route.
- `codex_sets.json`: Codex's own output, from running its code in scratch.
- `compare_codex.py` / `compare_codex.log`: comparison of labelled outputs.

Wall-clock times in the logs include a long period in which the machine was suspended.
CPU time per script ranged from seconds to about 50 minutes (m11_family, all eight cases).
