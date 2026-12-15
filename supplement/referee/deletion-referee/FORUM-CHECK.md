# Forum check: erdosproblems.com/forum/thread/1189 (read 2026-12-14)

Claude (claude-opus-5-5) read the thread in Máté's desktop app with its built-in browser. The page loaded normally; there was no challenge or CAPTCHA. The earlier HTTP 403 errors came only from automated fetches.

## Adenwalla's question

- Comment by **Adenwalla**, 12:10 on 17 Apr 2026. It closes with this question (quoted in full, for citation): "Given a minimal, non irreducible covering system, is it always possible to remove a modulus and form a minimal covering system with the remaining moduli?"
- **The reading is the non-trivial one.** The starting set is the modulus set of a minimal covering system and is not irreducible. One modulus is removed, and the residues may be re-chosen (the same comment talks of reassigning residues). The question is whether the remaining moduli carry a minimal covering system. The deletion result answers exactly this, in the negative: D13, and 13 is the least size.
- **The surrounding exchange** involves Woett (16 Apr 21:45; 17 Apr 12:24) and Nat Sothanaphan (17 Apr 10:52 and 13:32). Paratelligent's attribution "Adenwalla and Sothanaphan" is correct as far as the question is concerned. Woett's replies are about a different example (n_k ≥ 3·2^{k−3}).
- **Nobody in the thread answers the question.** The thread has 7 comments in all; the last, by BitterLemma on 17 Aug 2026, is a citation note about Simpson. New comments are now suspended.

## Proof claims tab (1 claim)

- The one claim is by Jeff Pickhardt and Omniscience Research Agent, submitted 2026-07-28, linking the Paratelligent paper.
- Its summary claims: the largest modulus is exactly 3·2^{k−3}; the smallest is k^{1+o(1)}; the largest reciprocal sum is Θ(log k); and the count is exp((4√τ/3+o(1))k^{3/2}/√log k).
- **Consequence for our §7.** The order Θ(log k) is claimed there for the maximal reciprocal sum, so our note no longer says "Θ(log k) for every k" as new. `main.tex` now credits [PP, §7] for the order and claims only the constant ½. The final wording waits for `reciprocal-referee/` (dk8827, Leung).
- The problem page was last edited 8 Apr 2026, and its text has no reciprocal-sum asymptotics beyond the trivial bound >1.
