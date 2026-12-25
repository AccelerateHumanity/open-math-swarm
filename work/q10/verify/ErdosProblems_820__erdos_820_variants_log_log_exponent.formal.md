# Referee report (faithfulness lens): Erdos820.erdos_820.variants.log_log_exponent

Verdict: not refuted under the faithfulness lens. The claim is conditional on APR (1983), which is published.

## What I checked
- The problem file /root/lab/fc/FormalConjectures/ErdosProblems/820.lean is identical to /root/lab/fc-main (diff is empty). I read the definitions of H and K: sInf over naturals with 2 ≤ k, truncated subtraction, H 0 = 0.
- I compiled /home/user/open-math-swarm/work/q10/scratch/verify/e820_cond.lean myself with `leancheck.py --probe`. It is conditional.lean plus `#print axioms` and `#check`. Result: exit 0. The axioms are propext, Classical.choice and Quot.sound only. The `#check` output shows the conclusion is literally the target statement: ∃ c>0, ∀ ε>0, (∃ᶠ n, exp(n^((c-ε)/log log n)) < H n) ∧ ∀ᶠ n, H n < exp(n^((c+ε)/log log n)), with the same coercions.
- Hypothesis: Pset n = {p < n+2 : p prime, p-1 ∣ n}. For n ≥ 1, every p with p-1 ∣ n has p ≤ n+1, so its card is ω*(n). The hypothesis says n^{c/loglog n} = exp(c log n/loglog n) < ω*(n) frequently. That is exactly (1.3) in Fan–Pollack, arXiv 2510.14167. I read the text locally at /root/lab/papers/2510.14167v1.txt. It attributes (1.3) to APR [1] "along a sequence of n tending to infinity". Its Theorem 1.1 proves it unconditionally with c2 = 0.6736 log 2, though that is a preprint.
- Edge cases in the Lean proof:
  - n ≥ 3 is enforced wherever log log n > 0 is needed.
  - H_spec needs n ≥ 1, and H_le_K needs n ≥ 2. Both appear only inside eventually/frequently filters.
  - Truncated subtraction k^n - 1 is handled with k ≥ 1.
  - sSup S is used with S nonempty (c₂ ∈ S) and bounded above (by C), so the junk value of csSup does not arise.
- Mathematical sanity:
  - Lower half: 2^{ω*} ≤ ∏p ≤ kH < H², and Y ≥ 3 > 2/log 2 gives log H > Y.
  - Reduction: monotonicity in x, then take the sup.
  - All of this is machine-checked.
- Intent: the formal statement only asks that limsup (loglog H)(loglog n)/log n be finite and positive. This matches Erdős's question as quoted in the docstring and in the erdosproblems mirror (search extract). The sharp value of c is not asked for.

## Remaining caveats (not flaws under this lens)
- APR is assumed, not proved in Lean. The APR paper itself was not opened, by me or by the claimant. I rely on Fan–Pollack's statement of it, which I read.
- I could not open erdosproblems.com/820, only a search extract via a mirror. It lists the problem as open, with a van Doorn comment sketching the c/loglog n lower bound. I also could not open the Palomar registry, the OMA PR, or the GitHub search (rate-limited).
- The sources I could reach show no earlier resolution of the two-sided statement. I am not calling it new.
