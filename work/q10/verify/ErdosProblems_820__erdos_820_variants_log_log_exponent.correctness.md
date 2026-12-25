# Referee report (correctness): Erdos820.erdos_820.variants.log_log_exponent

Verdict: no flaw found. The claim holds, conditional only on the Adleman–Pomerance–Rumely (APR) theorem.

## What I checked
1. **Lean.** I copied conditional.lean to work/q10/scratch/verify/e820_cond.lean and added `#print axioms` and `#check`. `leancheck.py --probe` exited 0.
   - Axioms: propext, Classical.choice and Quot.sound only.
   - The conclusion as printed is exactly the FC statement, about `Erdos820.H`. The file defines nothing in namespace Erdos820 and has no set_option, macro or extern tricks. Its only new def is `Swarm.Pset`.
   - The hypothesis is ∃ c>0, ∃ᶠ n, n^{c/loglog n} < #Pset n. For n ≥ 1, #Pset n = ω*(n), because p-1 | n forces p ≤ n+1.
2. **Math, by hand.**
   - H ≤ K for n ≥ 2: k = 2 is never in K's set, so the pair (2, K(n)) is valid.
   - Fermat step: if p-1 | n and p ∤ k, then p | k^n-1. Coprimality then forces p | kl. So 2^{ω*} ≤ kl < H².
   - Y ≥ 3 is enough, because (log2/2)Y² ≥ Y once Y ≥ 2/log 2.
   - Sup argument: for n ≥ 3, loglog n > 0, so the set S is downward closed. The upper half bounds S by log 2. Then c−ε ∈ S, and c+ε/2 ∉ S gives the eventual upper bound.
   - The τ(n) bound gives loglog K ≤ (log 2+o(1)) log n/loglog n.
3. **APR citation.** I read the Fan–Pollack text (arXiv 2510.14167, fetched with paper.py). Lines 104–115 state (1.3), ω*(n) > exp(c2 log n/loglog n) along a sequence n → ∞, and attribute it to APR [1]. Their Theorem 1.1 independently proves this with c2 = 0.6736 log 2. Either result supplies the hypothesis.
4. **Data.** My own script (e820_check.py) computed H(n), K(n) and ω*(n) for n ≤ 24. The values agree with the FC test values for H(1..10). In every case 2^{ω*} < H² and H ≤ K (n ≥ 2).

## Caveats
- There is no unconditional Lean proof: APR is taken as a hypothesis. I did not open the APR paper itself, only Fan–Pollack's statement of it and their own proof (Theorem 1.1).
- I could not open erdosproblems.com, Palomar or OMA.
- The sharp constant is not asked for by the formal statement.
