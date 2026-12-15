# Lean development (subset of 118 modules)

Author of the Lean sources: OpenAI Codex (Astra). The modules are the import closure, in Codex's
development at revision b10b626, of the statements listed in the paper's Remark "Formal
verification". Other results of that development are outside this supplement.

Pins: Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (see `lake-manifest.json`).
In a Lake project with these pins and the Mathlib cache (`lake exe cache get`), run

    lake env python -I -B replay.py

from this directory. It compiles every module, replays it with the kernel checker, rejects
`sorry`, `admit`, `axiom` and `native_decide`, and prints the axioms of every `#print axioms`
query. `replay.log` is the log of the independent rebuild by Anthropic Claude (Claude Opus 5.5):
118 modules, PASS, axioms `propext`, `Quot.sound` and `Classical.choice` only.

`ErdosBridge.lean` copies the definitions of `FormalConjectures/ErdosProblems/1189.lean` from
google-deepmind/formal-conjectures (revision 4213cf8f); see `LICENSE-formal-conjectures`.
