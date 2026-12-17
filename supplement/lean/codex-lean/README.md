# Lean proofs for the covering systems preprint

The [statement map](STATEMENTS.md) links each mathematical claim to its Lean declaration. The 283 modules are the transitive imports of those results, including the modules that state them. OpenAI Codex (Astra) wrote the Lean sources. Definitions adapted from Google DeepMind’s Formal Conjectures project (revision `4213cf8f`, file `FormalConjectures/ErdosProblems/1189.lean`) retain their [Apache license](LICENSE-formal-conjectures).

## What changed since version 1

The [inventory](SOURCE-GROUPS.tsv) identifies the 118 original modules. Their sources are unchanged after normalizing line endings. Another 22 modules cover the exclusions in Theorem 18(2) and the estimates in Theorem 25. The remaining 143 complete the proofs for Theorem 3 and the threshold in Theorem 22. In particular, Theorem 3 now has formal proofs of the spectrum and the classification at eleven moduli.

The Audit, Extremal and Odd families supply dependencies. Their further classification results are outside this paper’s claims. The Lean proofs check mathematical statements. The Python searches and their implementation are separate. See the parent directory for two standalone proofs.

For Theorem 22, `Deletion.adenwalla` gives a witness with deletion cost exactly k − 11 for every k ≥ 13. For Theorem 25, `Erdos1189.secondOrder` gives the second-order lower estimate with a loss of 6 for every k ≥ 5, and `Erdos1189.upperLimit` proves the limsup upper bound 3/2 − log 2. These stronger forms explain differences between the statements in the text and the formal development.

## Reproduce the checks

Use Python 3.12 and Lean 4.33.1 (commit `819816b2`) with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. In a fresh copy of this folder, run the following commands. Save any new logs outside this directory.

```sh
python -I -B verify.py
lake exe cache get
lake env python -I -B replay.py
```

The first command checks the supplied file inventory, SHA-256 digests with LF line endings, imports and source restrictions. The last command builds in a temporary directory, examines 743 axiom queries and runs the Lean kernel checker on each module. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. A successful run ends in `PASS`. The file `replay.log` records the scoped build by Codex. The order of independent modules can vary with parallel execution.

The log preserves four Lean style warnings. They concern consecutive introductions in `ExtremalFamily`, an unused parameter name in `OddPath`, an unused simplification rule in `AuditCertified` and tactic sequencing in `RhoGrow`. We kept the sources identical to those used for the independent check. Of the 743 axiom queries, 732 report all three permitted axioms, 10 report only `propext` and `Quot.sound`, and `Deletion.oneCase` uses none.
