# arXiv:2510.24280v2, Conjecture 17: already solved (by others)

**Source.** A. Bhagat, T. Kulkarni, U. Larsson, D. Murali, *Tie-breaking in self interest cumulative
subtraction games*, arXiv:2510.24280v2, Section 6, p. 12; outcome function: Definition 2.

**Statement.** For any S and any two tie-breaking conventions, the discrepancies are bounded: for each S and
X, Y in {FvF, FvA, AvF, AvA} there is C with |o^i_X(h) - o^i_Y(h)| <= C for all h >= 0, i = 1, 2.

**Verdict: already solved (true).** Lean 4 proof by the GitHub user McBMcResearch, dated 19 December 2026, merged
20 December 2026 as pull request 2 of
https://github.com/lean4human/L4H-20261211-061904-7FA0-BoundedPayoffDifferencesInCumulativeSubtractionGames
(`lean/proofs/proposition/Solution.lean`, commit 8be6937).
We claim no priority. We compared its target with Definition 2 (it matches; S may even be infinite)
and followed the argument by hand. We did not compile the file ourselves.

**The argument, restated from that proof.** Let m = min S. By induction on h:
(1) o1_X(h) + o2_X(h) <= h for all X;
(2) o1_X(h) + o2_Y(h) >= h - (m-1) for all X, Y.
For h < m both are clear. For h >= m, (1) is immediate from the recursion. For (2), let s be the move chosen under Y.
Then o2_Y(h) = o1_{d(Y)}(h-s), and o1_X(h) >= s + o2_{d(X)}(h-s) because s is also available under X. Add these and
use (2) at h-s for the pair d(Y), d(X).
Hence o1_X(h) - o1_Y(h) <= (h - o2_X(h)) - (h - (m-1) - o2_X(h)) = m-1, and likewise
o2_X(h) - o2_Y(h) <= (h - o1_X(h)) - (h - (m-1) - o1_X(h)) = m-1. So C = min S - 1 works.

**Our check.** `check_bound.py` (written independently) tested (1), (2) and the bound for 1500 random sets
(1 to 7 elements, max S <= 40), all heaps below 400, all pairs of conventions: no violation. The bound is attained, e.g.
S = {3, 26, 33, 38}, h = 157, FvF against AvF: discrepancy 2.

**Not searched.** Zenodo, Palomar registry, Semantic Scholar (blocked); one GitHub search phrase hit a rate limit.
