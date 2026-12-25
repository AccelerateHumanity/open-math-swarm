# Independent recomputation of two scout findings (not a verdict)

Separate code (`broken_diamond.py`, `differences.py`), exact integers, forward differences:

- L_4(Delta_2)(109) = -13805633620107050665 < 0: reproduced.
- L_4(Delta^3 p)(2162) < 0: reproduced, and 2162 is the last negative index below 2190.
- CORRECTION to `scout/c016.json`: there are 198 failures with 1767 <= n <= 2162 (all the even n), not 202.
  The scout's script counted from n = 1760.

## PRIOR ART: Conjecture F (Yang, arXiv:2305.17864, Conjecture 6.2) is ALREADY SETTLED

Left to Solve / Open Math Agents, pull request 57647 of 29 November 2026
(https://github.com/lefttosolve2/open-math-agents/pull/57647), file `proofs/arxiv-2305.17864.lean`: a Lean proof
that twice L_4(Delta_2)(109) = -27611267240214101330 < 0, although the claimed threshold is 106. This is the same
counterexample. It also refutes the quartic-invariant threshold for broken 1-diamonds (negative at 14).
The file was read through git; the pull request's discussion was not. Verdict for this item: already_solved.
Still to check: whether anybody has treated arXiv:2312.10909, Conjecture 5.1 (differences of p and pbar).
