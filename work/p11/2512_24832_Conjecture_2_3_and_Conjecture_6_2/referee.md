# Referee report: arXiv:2512.24832, Conjectures 2.3 and 6.2

**Result: no flaw found (not refuted).** The proof depends on the paper's Proposition 6.1 (upper bound), which in turn quotes Boroczky's hyperbolic area inequality. I did not re-prove that inequality.

## Statement
It matches the paper: with pi/alpha = k/2, the radicand is (k/2-1)(k/2-3)n^2 + 6(k/2-1)n - k + 3 = Q(n)/4. For k = 7 this is (5/4)n^2 + 15n - 4.

## Steps re-derived
- Floor formula <=> (s-2)^2 < Q <= s^2 (s >= 1): correct.
- Identities (A), (B), (C): confirmed with sympy (`referee/check.py`).
- Induction: m < n and m+1 < n hold for n > 3. J >= 1 because k >= 7 and letters are <= 3. U(j) has leading coefficient -4 and is positive at both ends. Base cases n = 1, 2, 3 are correct.
- Lemma 2: boundary length grows by J >= 1 at each stage; the back-degrees, the claim on neighbours of v_i, and the final degree k are correct, including stages 0, 1, 2. The Killing-Hopf step and the distance argument (h > d/2, open stars) are correct.
- Upper bound: I re-derived the peeling step of Prop. 6.1, including x < n (equivalent to (n-3)^2 + k - 3 > 0), the bound on r, monotonicity in b, and the final identity (sympy). The induction is sound given Lemma 3.4. The reduction to 2-connected graphs is the standard rotation argument.
- Alternative input: Bowen's theorem (Theorem 5.1 of the paper) together with Prop. 4.1 gives the same for k = 7.

## Own computations
- Word sums against the exact integer floor: k = 7..40, 99, 1000 and all n <= 200000, no mismatch.
- Explicit spiral, 300 points, hyperboloid model with 60 digits, k = 7, 8, 9, 11: minimum distance d(k) up to rounding, each fan closes on v_{i+1}, back-degrees equal the word.
- `arith.lean` recompiled with the probe: `spiralEdges_eq` uses only propext, Classical.choice, Quot.sound.

## Minor remarks
- The write-up says `draft.lean` rests on `geo_lower` and `geo_upper`. In the current file `geo_upper` is derived from a peeling lemma `geo_peel`; the text should be updated. The geometry is not formalized.

## Prior art
- Files for this paper in lefttosolve2/open-math-agents (main and PRs 227349, 244231, 292850, 93084, 156967) were read in part from git: they concern Conjectures 2.5 and 2.6. PR 227349 assumes the layer counts of Prop. 2.4 and the linear bound of Prop. 6.1. No floor formula for all n was seen.
- Roldan and Toala-Enriquez, arXiv:2206.14910, Theorem 1.5: a closed formula of another kind (layer index, error term) for the minimum perimeter by number of tiles. By duality it concerns the same extremal counts, and the paper cites it, but the square-root floor formula is not stated in the parts I read. It should be cited as closely related.
- Web searches with several phrasings found no proof.
- Not searched: Zenodo, Palomar registry, Semantic Scholar (blocked); several GitHub phrase searches (rate limit). The truth-mines pull requests listed by the lookup were judged by title only (two-distance sets).
- Bowen's and Boroczky's original papers were not opened.
