# Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three

**Formal statement.** For n : ℕ with 21 ≤ n, `distinctCount 3 n ≤ oddCount 3 n`. Here pre_3(p) is the multiset of
products of 3 parts at distinct positions, and the two sides count the multisets in pre_3(P(n)) without repetition,
respectively with all entries odd. Both sets are finite, so `ncard` is the true cardinality. No formalization flaw was found.

**Verdict: solved_in_literature.** The proof is by GitHub user n1ghtr1der365, repository
https://github.com/n1ghtr1der365/partitions_e3 (commit 4f978af, 2026-12-24, file PROOF.md), announced in
https://github.com/google-deepmind/formal-conjectures/pull/11798. We claim no part of that proof.

**What is settled in which way.**
- n ≥ 100000: the author gives a Lean proof (Palomar PALOMAR-2026-12-24-000294 according to the PR; we could not open the registry).
- all n ≥ 21: PROOF.md, a written proof that uses an exact computer check for 21 ≤ n ≤ 99999. That range is NOT proved in Lean,
  and PR 11798 therefore leaves the full statement tagged open.

**The author's argument, as we checked it.** D(m) = number of partitions of m into distinct parts.
1. o_3(n) ≥ 1 + D(n-2): pre_3 is injective on odd partitions with at least two 1s (read off the number of 1s from C(c,3), then
   the multiplicities of the other parts in increasing order).
2. For n ≥ 40, d_3(n) ≤ 1 + p_3(n) + R_S(n), with S = {1,2,3,4,5,6,8,9,10,12} and R_S(n) the number of distinct partitions of n
   whose parts in S contain no four distinct a,b,c,d with ab = cd. (Such a quadruple has sum ≤ 39 < n, so a fifth part x exists and abx = cdx.)
3. For n ≥ 82, D(n-2) - R_S(n) ≥ (430/1024) D(n-50) - (38/887) D(n+42), from monotonicity of the counts avoiding S.
4. For m ≥ 99102, D(m-1) ≥ (43/44) D(m) and D(m) ≥ 150 m^2. With 1-3 this gives n ≥ 100000.
5. 80 ≤ n ≤ 99999: exact check of D(n-2) ≥ floor(n^2/12) + n + R_S(n). 21 ≤ n ≤ 79: direct enumeration.

**Our check.** We read PROOF.md line by line and found no gap. We did not run the author's code or build the author's Lean files.
We wrote a separate exact-integer script (`scratch/Arxiv_2408_13346_PartitionsElementarySymmetric/recheck.py`, about 13 s) and every check passed:
- n ≤ 32: o_3 and d_3 computed from the definition over all partitions; o_3 < d_3 only for n = 6, 8, 10, 12, 14, 16, 18;
  o_3(21), d_3(21) = 76, 69; o_3(22), d_3(22) = 84, 82.
- 33 ≤ n ≤ 46: exact o_3(n) is at least the upper bound for d_3(n). 47 ≤ n ≤ 79: 1 + D(n-2) is at least that bound.
- 80 ≤ n ≤ 100000: the inequality in step 5, with D computed by a different recurrence (theta series over squares).
- the constants of steps 3 and 4 (prefix sums of the subset-sum histogram in place of the greedy matching; base case t = 199; final margin > 1/150).

**Remaining uncertainty.** 21 ≤ n ≤ 99999 rests on two independent programs, not on a proof assistant.

**Other hits.** lefttosolve2/open-math-agents PRs 26448, 30227, 160857 use the same arXiv number; the proof file seen in 30227 concerns
pre_2, not this statement. Not reachable: arXiv full texts, Zenodo, Palomar, Semantic Scholar.
