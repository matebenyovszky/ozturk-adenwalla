# Supplementary material

Paper: *Moduli of minimal covering systems need not form irreducible covering sets: the threshold is eleven moduli*, by Máté Benyovszky (ORCID 0009-0001-5301-6140). DOI: https://doi.org/10.5281/zenodo.25344241

This archive holds every program, log and formal proof cited in the paper's sections "Methodology" and "Computational verification", and extracts of the referee reports. The programs use Python 3.12. All of them use exact integer arithmetic and the standard library only, except those in `referee/reciprocal-referee/`. Those also need numpy and scipy: the HiGHS mixed-integer solver, in floating point, decides some non-coverability questions, and every positive answer is re-checked by exact sieving. They are auxiliary checks of Propositions 23 and 24, which are proved in general.

## Layout

| Folder | Contents | Produced by |
|---|---|---|
| `paper/` | `main.tex` and the compiled `main.pdf` | |
| `codex/` | The primary searches, the proofs (`Proof.md`), the Lean files and `replay.py` | OpenAI Codex (Astra) |
| `codex/frame/` | `frame_exact.py` and its log, from commit 3726a1d: an exact check that M_x is IRR for x = 5, 7, 8, 9 | OpenAI Codex (Astra) |
| `codex/deletion/` | `deletion.py`, `witness.py` and their logs, from commit 36530e9 of the working repository | OpenAI Codex (Astra) |
| `referee/` | Programs written independently of `codex/` (shared helpers in `common.py`), their logs, and `REVIEW-extract.md`, an extract of the referee report | Anthropic Claude (Opus 5.5) |
| `referee/deletion-referee/` | Independent check of the block lemma and the deletion theorem, with the full report `REVIEW.md` and the forum check `FORUM-CHECK.md` | Anthropic Claude (Opus 5.5) |
| `referee/reciprocal-referee/` | Independent check of the monotonicity and digit-frame propositions, with `REVIEW-extract.md`. `t2_digit.log` covers x = 5, 7, 8, 9; the x = 9 case finished after the referee summary was written (see the note in the extract) | Anthropic Claude (Opus 5.5) |
| `lean/` | Standalone kernel logs, toolchain pins and the [283-module proof guide](lean/codex-lean/README.md) with the scoped replay log | OpenAI Codex (Astra), independent checks by Anthropic Claude |
| `replay_all.py` | Re-runs the programs and compares their output with the logs | |

## Claims and the programs that check them

| Claim in the paper | Primary | Independent check |
|---|---|---|
| Thm 2(1): every MIN set with k <= 10 is IRR | `codex/ozturk_104.py`, `codex/audit_104.py` | `referee/check_104.py`, `referee/check_104_nolemma.py` |
| Example (k = 11) and Thm 2(2) | `codex/ozturk_104.py`, `codex/Ozturk104.lean` | `referee/check_104.py` |
| Spectrum theorem and the finite proposition | `codex/spectrum.py`, `codex/audit_spectrum.py` | `referee/check_spectrum.py`, `referee/check_witnesses.py` |
| Split theorem (Problem 10.2) | `codex/ozturk_102.py`, `codex/split_family.py`, `codex/SplitCore.lean` | `referee/check_102.py` |
| Binary splits theorem and table | `codex/binary.py`, `codex/audit_binary.py` | `referee/check_binary.py` |
| Block lemma and deletion theorem (Adenwalla's question) | `codex/deletion/deletion.py`, `codex/deletion/witness.py` | `referee/deletion-referee/m11_family.py`, `direct.py` (all MIN sets of sizes 11 and 12), `lemma_bruteforce.py` |
| Monotonicity of S_max and the digit frame M_x (auxiliary; proved in general) | `codex/frame/frame_exact.py` (x = 5, 7, 8, 9) | `referee/reciprocal-referee/t1_monotone.py` (binary move), `t2_digit.py` (x = 5, 7, 8, 9) |

`deletion.py` runs two searches (translation and digit-symmetry reduction) that share their extension logic; they agree, but they are not independent of each other. The independent check is in `referee/deletion-referee/`, which imports no Codex code.

The MIN counts 1, 4, 15, 65, 318, 2102 for k = 5..10 also agree with Öztürk's counts of irreducible covering sets (preprint, Propositions 9.1–9.2), which were obtained by a different method.

## Running

From this folder:

```
python -B replay_all.py
```

runs every program estimated at 15 minutes or less and compares its output with the shipped log, with run times masked. `--budget 120` raises the limit (minutes) and `--all` runs everything; the longest runs (`t1_monotone.py`, `m11_family.py`, `direct.py 12`) take five to seven hours each and use `multiprocessing`; `t2_digit.py` takes about four hours in one process.

The Lean files check with Lean 4.33.1 and Mathlib; see `lean/README.md` for the exact pins and commands, and `lean/codex-lean/README.md` for the 283-module development. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

`SHA256SUMS.txt` lists a checksum for every file. Line endings in text files are normalised to LF, so checksums computed on a Windows checkout with CRLF line endings will differ.

## Version 2

The [statement map](lean/codex-lean/STATEMENTS.md) connects the paper to 34 formal declarations. The Lean project extends the [version 1 supplement](https://doi.org/10.5281/zenodo.25182508) from 118 to 283 modules. It adds proofs for the spectrum at every size, the binary exclusions at eight, the sharp deletion threshold and the reciprocal-sum estimates. The mathematical statements, proofs in the paper and standalone checks are unchanged.

The scoped replay log is from Codex. The independent verification by Claude used a larger development. Only the import closure for this paper and the stated consequences is included here.

The computational review reports reflect the drafts they examined. The final manuscript gives the current references and attribution, including earlier results on reciprocal sums.

The paper and original material are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The adapted definitions from Formal Conjectures retain their Apache 2.0 notice and license in lean/codex-lean/LICENSE-formal-conjectures.
