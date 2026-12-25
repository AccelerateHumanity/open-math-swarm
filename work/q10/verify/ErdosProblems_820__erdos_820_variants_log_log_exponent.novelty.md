# Novelty/literature check: Erdos820.erdos_820.variants.log_log_exponent

Verdict: not refuted. The claim is consistent with the literature. Its one unformalized input (APR) is a published theorem, quoted correctly.

## What I checked
- I read the Lean statement in /root/lab/fc/FormalConjectures/ErdosProblems/820.lean. It matches fc-main HEAD, and the problem is still tagged `research open`. Only pr/8871 touches the file among the local PR branches.
- I read Fan–Pollack, arXiv 2510.14167, from the local copy /root/lab/papers/2510.14167v1.txt. Around line 104 it states that APR [Ann. Math. 117 (1983) 173–206] proved ω*(n) > exp(c2 log n / log log n) along a sequence of n → ∞ (eq. (1.3)). It also states that the APR conjecture of the constant log 2 is still open. So the hypothesis `hAPR` in the Lean file is exactly the quoted statement: n^{c/LL} = exp(c log n/LL), and Pset n has card ω*(n).
- I checked the math by hand:
  - **Lower half.** Every prime p with p−1 | n divides kl. The product of these primes is at least 2^{ω*}, so 2^{ω*} ≤ kl < H². Then log H > (log 2/2)·n^{c/LL} ≥ n^{(c/2)/LL} eventually.
  - **Upper half.** H ≤ K for n ≥ 2. K ≤ exp(50 τ(n) log² n), and τ(n) log² n ≤ n^{(log 2+ε)/LL}, because log² n = exp(2 LL) = n^{o(1/LL)}.
  - **Reduction.** sup S works because S is downward closed. Note that c+ε/2 ∉ S gives eventually H ≤ exp(n^{(c+ε/2)/LL}) < exp(n^{(c+ε)/LL}).
  - Every step is routine.
- Web searches (extracts only):
  - A mirror of erdosproblems.com/820 lists the problem as "Progress", last verified 2026-01-16. It says that van Doorn sketched in the comments a lower bound of the shape exp(n^{c/log log n}) for infinitely many n, and that Erdős had proved the (log log n)^2 version.
  - Nothing contradicts the claim.
  - The formal statement only asks that limsup loglog H · loglog n / log n be in (0, ∞). The sharp-constant question (log 2) is not part of it.

## Sources not opened
erdosproblems.com/820 (blocked; only search extracts and mirror snippets seen), the APR paper itself (statement known via Fan–Pollack and standard citations), the OMA PR and the Palomar registry.

## Caveats
- The result is conditional in Lean only on APR, a published theorem; there is no unconditional Lean proof.
- From the extracts, the lower half appears to be essentially van Doorn's comment on erdosproblems.com. So this is likely a known or folklore observation, not a new result.
