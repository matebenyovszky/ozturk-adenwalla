# Moduli of minimal covering systems need not form irreducible covering sets: the threshold is eleven moduli

[Máté Benyovszky](https://orcid.org/0009-0001-5301-6140) · Preprint v2 · 17 December 2026

[Read the PDF](supplement/paper/main.pdf) · [Cite the Zenodo record](https://doi.org/10.5281/zenodo.25344241) · [Download the release](https://github.com/matebenyovszky/ozturk-adenwalla/releases/tag/v2.0.0)

In a minimal covering system, deleting any one congruence leaves some integers uncovered. Could a proper subset of the moduli cover all integers if we chose new residues? The answer is no through ten distinct moduli. At eleven, exactly six sets admit such a cover. The paper gives an explicit example with least common multiple 144.

The paper also answers Öztürk’s question about splitting a modulus and Adenwalla’s question about deletion. Eight is the smallest input size for which a binary split can produce a reducible set. Starting at thirteen moduli, there are minimal non-irreducible sets for which no single deletion leaves the moduli of a minimal covering system.

## Follow-up preprint

[Deletion, periods and reciprocal sums in minimal covering systems](https://doi.org/10.5281/zenodo.25425745) gives written proofs of deletion results from these Lean supplements. It also bounds the period of a proper subset that itself admits a minimal cover and derives the reciprocal-sum distribution at maximum period from Pollard’s classification. The [article page](https://matebenyovszky.github.io/deletion-periods/) links to the PDF and reproducibility materials.

## What changed in version 2

The [first version](https://doi.org/10.5281/zenodo.25182508) included 118 Lean modules. Version 2 preserves the mathematical statements and proofs in the paper and expands the Lean project to 283 modules. The additions cover the spectrum in Theorem 3, the exclusions in Theorem 18(2), the sharp threshold in Theorem 22 and the bounds in Theorem 25. The [statement map](supplement/lean/codex-lean/STATEMENTS.md) links to the corresponding Lean declarations. The [module inventory](supplement/lean/codex-lean/SOURCE-GROUPS.tsv) identifies the original and additional sources.

## Check the results

The [supplement](supplement/README.md) maps the claims to programs, logs and independent checks. It is the unpacked Zenodo archive. The release includes the original PDF and ZIP with their SHA-256 checksums.

With Python 3.12, NumPy and SciPy installed, run the shorter checks from the repository root.

```sh
cd supplement
python -B replay_all.py
```

By default, the script selects programs estimated to take at most 15 minutes each. Use `--all` for the full computation, which includes several multi-hour searches.

For the [283-module Lean development](supplement/lean/codex-lean/README.md), start at the repository root with Lean 4.33.1 available through elan.

```sh
cd supplement/lean/codex-lean
python -I -B verify.py
lake exe cache get
lake env python -I -B replay.py
```

The paper’s “Formal verification” remark specifies which statements are formalized. See the [Lean guide](supplement/lean/README.md) for additional standalone proofs and toolchain details.

## Attribution and reuse

Section 2 describes the work of OpenAI Codex (Astra) and Anthropic Claude (Opus 5.5) on discovery, proofs, computation, checking and writing. Section 8 credits earlier results on reciprocal sums.

The paper and original material are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Definitions adapted from Formal Conjectures retain their [Apache 2.0 license](supplement/lean/codex-lean/LICENSE-formal-conjectures).
