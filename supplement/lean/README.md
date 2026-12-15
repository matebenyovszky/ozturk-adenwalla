# Lean files

`Ozturk104.lean` and `SplitCore.lean` (in `../codex/`) were checked with Lean 4.33.1
(commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. The original check ran inside
google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, which pins
that Mathlib revision. `lakefile.toml` and `lean-toolchain` here give the same pins on their own.

```
lake exe cache get
lake env lean ../codex/Ozturk104.lean
lake env lean ../codex/SplitCore.lean
```

`kernel.log` is Codex's run; `kernel_rerun.log` is the referee's independent rerun. Expected axioms:
`[propext, Classical.choice, Quot.sound]` for `Ozturk104.minimal_big`, `covers_small` and
`counterexample`, and `[propext, Quot.sound]` for `SplitCore.hit`. No `sorry`, no
`Lean.ofReduceBool`.
