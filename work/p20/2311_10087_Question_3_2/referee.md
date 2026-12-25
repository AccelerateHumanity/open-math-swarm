# Referee report: arXiv:2311.10087, Question 3.2

**Result: not refuted.** Every step of `writeup.md` was re-derived by hand; no gap was found.

## Statement
Compared with the text of the paper (Question 3.2, p. 8). It matches; c may depend on p ("for any p there exists c").

## Proof, step by step
- **Reduction (1).** For distinct (u,v),(u',v') in A1 x A2 with equal sums, v'-v and u'-u are nonzero with the same sign, so ordered coincidences = |F| + 2X. E|F| = p^2 n^2/16 asymptotically, so |F| >= p^2 n^2/20 whp. Correct.
- **Lemma 1.** max pmf <= 1/sqrt K <= 2/G; the outer cells are charged to distinct neighbouring cells (total <= 1/G) and three cells remain (<= 6/G). The digit map is a bijection onto {0,...,G^3-1}. Correct.
- **Lemma 2.** l >= 80, G^2 <= 4K <= l/20, floor(x) >= x/2 for x >= 1, mean number of active pairs >= 2K, Chernoff exponent mu/8 >= q0 l/160. Given exactly one element of a pair, both choices are equally likely for every p. Correct.
- **(2), (3), Lemma 3.** 4s/n <= d < 8s/n, and sums with the same d are spaced by >= d. With a = 4t/n in [4, 4n], the mass is <= 12n + 1 + w(1/4 + ln 4) < 16w. Correct.
- **Lemma 4.** Q and P(m-l) are F_{m-l}-measurable; members of Q are more than n/8 apart; the sum over m is O(1 + n Lambda^{-3/2}). The bound holds for every fixed t, hence at the stopping times (finitely many values). Markov gives factor 1/2 per block of H hits; 2^{-j} <= n^{-3} covers the union over s <= n^2. Correct.
- **Lemma 5.** For each e at most n pairs; the three ranges give O(n^{1.9} log n), O(n^{1.8}), O(n^{1.8} log n). Correct.
- **Section 5.** n <= w = Theta(n^{1.05}) <= s0 = n^{1.7}, so Lemma 3 applies. For m > n/2 + L the block (m-L, m] lies in (n/2, n], and P(v), v <= m-L, is determined outside it. 343*16 = 5488 < 6000. Y_m is G_m-measurable, so covariances vanish at distance >= L. Variance O(n^{3.9} log n), and Chebyshev is uniform over A1 in E1. The constant c does not depend on the failure probability. Correct.
- Final constant: c = p^4/(400*12005), about 2.1e-7 p^4. Correct.

## Own computations (`referee/ref.py`)
- Lemma 1: exact cell sums over all cell offsets (G * sum of beta <= 1.91, claimed <= 7), and an exact test with periodic g (<= 1.19, claimed <= 343), for 13 values of K up to 65.
- Samples for p = 0.05, 0.2, 0.5, 0.8, 0.95 and n = 500 to 4000 (5 samples each, 3 for n = 4000): the coincidence identity and rho(s) <= 4s/n + 1 held; window mass / w <= 0.65 (claimed <= 16); X/n^2 <= 0.0063 and not growing with n; |S(A)|/n^2 roughly constant in n (about 0.088 for p = 0.5). Consistent with the claim, not part of the proof.

## Prior art
No earlier answer found.
- Read or searched in full text: Beker's paper; Hegyvari-Pach-Tang arXiv:2611.30462 (cites Beker, does not treat random subsets); arXiv:2603.09939 (cites Beker as related work only).
- Repository copies searched: formal-conjectures, math-programme (its note on Problem 356 says typicality is left open), solved-conjectures (its results on Problem 357 are different), lean-genius, open-math-results.
- Six web searches: extracts only.
- Not opened: bodies of formal-conjectures issue 6448 and PR 6174, MATH-PROGRAMME issue 1626, solved-conjectures issues 1123 and 1349, lean-genius PR 494; arXiv:2612.41269 (title on subset sums; not in the bulk copy). Zenodo, Palomar and Semantic Scholar are blocked.

## Limits
The proof is not formalized: the probabilistic theorem `core` in `draft.lean` is a `sorry`. This report is a check by one AI referee.
