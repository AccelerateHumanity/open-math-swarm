# Referee report: Questions 5 and 6 of arXiv:2611.09463 (route A)

**Result: no flaw found (refuted = false).** The whole write-up was re-derived by hand.

## Statement
- Compared with the text of arXiv:2611.09463v1: Questions 4-6, Properties A/B/C, "almost surjective" (f(A) is a delta-net) and floor-preserving maps are quoted correctly.
- Semrl's article itself was not opened; it was compared only through this paper.
- "Characterize" is open-ended. The criterion is intrinsic (E and X only) and non-tautological, but condition (iii) is a condition on X inside C(E), not a classical named property.

## Steps checked
- **(4)=>(3).** The Tietze induction (B_n\Z is compact by (ii)), homogeneity of h_phi for either sign of c, periodicity, slopes in [1/2,3/2], h_{phi_0} != 0, surjectivity through the inverse maps, and strict inequalities (the norm is attained on E) are all correct.
- **Normalisation.** Lemma 2.3 of the paper covers non-separable X and dense A. It rests on a cited nearisometry theorem, which I did not re-prove.
- **Lemma 3.1.** Reduction to extreme points, Choquet slices and the choices of c are correct for d = 0, 1 and in (b).
- **(3.1)-(3.5) and Z.** Semicontinuity, continuity of a_n along nets, and the claim that n/|c| is an integer are correct. (i), (ii) and N_Z = N follow.
- **4.1.** The compactness argument for (alpha) includes c = 0. The closing-off, and the descent of f and mu, are correct.
- **4.2-4.3.** (4.2) follows by dominated convergence. The Fourier step is valid because theta^ vanishes near 0, so multiplying by the 0-homogeneous chi keeps a Schwartz function. The tail and martingale argument is correct. The monotone class step also needs the case chi = 1, which is (4.2).
- **4.4.** Sigma(pi) is the saturated Borel sigma-algebra (Lusin separation). The passage from Delta d(nu) = 0 on it to h_eta constant, |lambda|-a.e., and then to int f_0 d(nu) = 0, is correct.
- **Theorem 2.** The set E for X_theta, attainment of the norm, the map in (a), the integrality argument in (b) and the M-ideal argument in (c) are correct. So the criterion "fails B iff there is a nonzero C_0(L) M-ideal" is indeed false.
- **Corollary 3** is correct.
- **Consistency.** For reflexive X the criterion reduces to a one-dimensional l_infinity-summand, which is Theorem 5.12 of the paper.

## Own computation
`referee/check.py` (exact rationals, written independently): 12000 pairs in X_{1/q}, q = 2, 3, 5, most with distances near integers, gave no violation of the step property for the map of 5(a). Periodicity, slope and positivity of h_phi were also confirmed for sample sets Z. For theta = 2/3 the rescaling forced by homogeneity breaks g(t+1) = g(t)+1, as the theorem predicts. This tests the easy direction only; the hard direction rests on the hand check.

## Prior art
- `prior.py` (run twice) and four web searches found no characterization beyond the reflexive case. Search extracts only; apart from the source paper no hit was opened.
- Not searched: Zenodo, Palomar, Semantic Scholar (blocked). The GitHub query "step-isometry Banach" was rate-limited in both runs; the queries "step-isometries" and "Semrl step isometry" and the arXiv number returned nothing.
- Novelty is therefore likely but not certain.
