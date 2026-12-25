# Referee report: arXiv:2611.21947, Problem 52, first question

Verdict: not refuted. I found no flaw; every step was re-derived.

- **Statement.** Compared with Problem 52, Definition 1 and formula (19) of the paper. The reading (one sequence k_n, a constant D(alpha) for each alpha) is the strong uniform one. Only the first question is settled.
- **Step 1.** Theorem 53 is quoted correctly. It is Theorem 1.3 of arXiv:2607.27041v2. I also proved it independently: put K in Loewner position (K in B, contact points u_i, weights c_i) and let m be a Minkowski centre. For a unit vector v put h = h_K(v). Then sum c_i (h - u_i.v)(s h - (s+1) m.v + u_i.v) >= 0 gives s h^2 - (s+1) h m.v >= 1/n. Since h >= max(0, m.v), this yields h - ((s+1)/(2s)) m.v >= 1/sqrt(ns), so K contains a ball of radius 1/sqrt(ns).
- **Step 2.** The criterion is Theorem 2.3 of arXiv:1010.4229v2 as quoted. The normalisation, signs and rescaled weights are correct.
- **Step 3.** Correct, including |J| > alpha^2 n/2.
- **Step 4.** Correct: k + 2k^2/eps <= alpha^2 n/2 < |J|.
- **Step 5.** Correct: 1/(1+s) <= eps/k holds because alpha^2 sqrt(n) >= 8 when k >= 1. The Neumann bounds, the nonnegativity (1/(4k)) and the coordinate sum (<= 1) all hold.
- **Corollary.** Correct, including small n, where d_BM(K,T) <= k^2.

Computations (own code, in `referee/`):
- `lemma.py`: 20000 instances of step 5 at extreme admissible entries, no violation.
- `end_to_end.py`: six concrete bodies (simplex cut by random halfspaces, n = 60 to 420). Asymmetry, centre and contact data come from linear programs. All identities of steps 2 and 3 hold to 3e-11, and the inner simplex of step 5 is contained as claimed. Five runs use k above the theorem's range; the run n=420, k=2 is inside it. All six bodies have s close to n, so small alpha was not tested numerically.

Prior art: nothing found that settles the question. Searched: prior.py (two runs, partly rate-limited on GitHub) and several web searches (only extracts seen). In arXiv:2607.27041 I read the introduction and part of Section 4 and searched the rest by keyword; its stability results need s >= n - eps. Not searched: Zenodo, the Palomar registry, Semantic Scholar. Novelty is therefore not certain.

Lean: `draft.lean` was read, not compiled here. Its proof is `sorry`, so there is no formal verification.
