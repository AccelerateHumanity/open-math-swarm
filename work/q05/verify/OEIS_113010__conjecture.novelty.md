# Referee (literature lens): OEIS A113010 conjecture

Verdict: not refuted. The claim is partial (computational evidence only); it is consistent with the literature.

- Formal statement: `∃ n, a n = n ∧ n ≠ 1 ∧ n ≠ 32`, with a n = len(digits n)^(digit sum). a 0 = 0^0 = 1 ≠ 0, so 0 is not a fixed point. The statement matches the OEIS question "Are there any others?".
- Reduction: n = d^s with d digits. That is correct. For d = 1, n = 1.
- Independent exact check: /home/user/open-math-swarm/work/q05/scratch/verify/a113010.py covers all d < 4000. It enumerates every s with 10^(d-1) ≤ d^s < 10^d using integer comparisons only. It found only (2,5,32), which agrees with the claim.
- Literature, from search extracts only (I could not open oeis.org):
  - https://oeis.org/A113010 says the only fixed points are 1 and 32.
  - A comment there by Chai Wah Wu, dated Feb 28 2019, reports no others below 10^1000.
  - I found no proof of the general case and no known theorem that contradicts the claim.
  - Related but not applicable: arXiv 2008.08187 (Hardy's apology numbers) and arXiv 2511.15850 (bounds on digit sums of powers). I did not read either.
- Sources I could not open: the OEIS page itself, Zenodo, Palomar, and the GitHub issues and PRs.
- Note: the claim to have checked below 10^19999 is the agent's own result and goes beyond the OEIS figure. I re-verified it only for d < 4000.
