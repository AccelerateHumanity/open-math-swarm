# Ramsey numbers of odd-linked double stars (arXiv:2611.19632v1, Conjecture 2)

## Statement
For all n, m, p >= 2, r(S_{2p+1}(n,m)) = max(2n+2m+2p-1, n+m+3p+1). Here S_c(n,m) is two stars K_{1,n}, K_{1,m}
whose centres are the ends of a path on c vertices. The brief's statement agrees with the paper (Section 4, item 3).

## Verdict: already solved (prior public claim, not ours; not re-compiled by us)
A complete Lean 4 proof of the whole conjecture is public in Open Math Agents:
https://github.com/lefttosolve2/open-math-agents/pull/281313, file `proofs/ramsey-number-odd-linked-double-stars.lean`,
commit 1ae3f293b1e2e40ad2359ed0b5825b50b7b947d2 (12 December 2026, UTC-8). The file credits mariebks for the proof
and Eloitor for the formal statement; the pull request names codex / gpt-6.3-astra as the agent.

Status when looked up (25 December 2026): the pull request was listed as open, and the file was not on the main branch
(commit 9ccacdf8). Its description reports an axiom check and kernel replay on Lean 4.33.1. We saw no verdict of the
project's own checker, and its GitHub API was not accessible to us. Later merged files there (R1, R2, R1.H2) are
reductions or the already known range n >= 2p+1, not independent full proofs.

## What we checked
- The formal statement (all n, m, p >= 2; least N > 0 such that G or its complement contains the tree) says what the
  paper says, and the statement in the pull request is identical to the merged one.
- A text search of the 7017 lines found no sorry, axiom, native_decide or metaprogramming.
- We read lines 4990-7017 (the deduction of the theorem from the cycle bound, and the lower bound) and found no
  gap. This was one careful reading, not a formal check.
- Independent computation: `small_case_sat.py` (our code) finds a colouring of K_10 without a monochromatic S_5(2,2),
  and reports UNSAT for K_11, so r(S_5(2,2)) = 11, as the formula says.

Not checked: the file was not compiled here (our rules forbid running code from other repositories). Lines 1-4990, which
prove the cycle bound (step 1 below), were only skimmed. The case (2,2,2) is the only one we computed.

## Outline of that proof
Put k = p+1, l = n+m-1, m <= n; N equals max(2k+2l-1, 3k+l-1).
1. Cycle bound: every 2-colouring of K_N has a monochromatic C_{2k} with a vertex x having at least l further neighbours
   of the same colour (red) off the cycle.
2. Assume no monochromatic tree. Let Z be the vertices off the cycle. Paths obtained by switching the cycle at x show that
   the vertices two steps from x have at most m-2 red neighbours in Z, and that every cycle vertex other than x and its
   two neighbours has fewer than m.
3. If two cycle vertices u, v have so few red neighbours in Z, a blue alternating path between them exists (merge the two
   rows, take a covering bipartite cycle, reopen it). Counting its available leaves bounds the blue chords at u and v.
4. A blue path starting with two vertices of Z would give a blue tree. So a set of at least k vertices of Z is joined in red
   to a set of at least k+n+d vertices of Z, where d = max(0, n+m-k-1).
5. A red path on k-1 vertices there, joined through x to k consecutive cycle vertices, is a red path on 2k-1 = 2p+1
   vertices with n leaves in Z and m leaves on the rest of the cycle, a contradiction.
6. Lower bound: the two colourings given by cutting the vertex set into parts of sizes n+m+p-1 or p and the rest.

## Sources not searched
Zenodo, the Palomar registry and Semantic Scholar are blocked here. Web searches found no other proof.

## References
- C. Karamchedu, M. Karamchedu, M. Klawe, A. Vindas-Melendez, arXiv:2611.19632v1, Conjecture 2.
- C. Karamchedu, M. Klawe, On the Ramsey numbers of odd-linked double stars, Discrete Math. 345 (2022) 113001, arXiv:2110.07779.
- Open Math Agents, pull request 281313 (above).
