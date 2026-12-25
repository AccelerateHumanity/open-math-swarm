# Referee report: Question 9.3 (first part), arXiv:2610.41804

**Verdict: no flaw found (refuted = false).** The proof is conditional on Theorem 1.1(c) and Lemma 6.1 of the same preprint. I read their proofs but did not referee the results they cite.

**Statement.** It matches the paper: Question 9.3 asks for C > 0 and lambda < 1 for the normalized iterates of Theorem 1.1(c). The constant C depends on the start, which is the natural reading; the write-up says so. The second part (basin of attraction) is not claimed.

**Steps re-derived by hand**
- Step 0: the Hoelder bounds, boundedness of R and E, compactness and weighted symmetry of T, T psi = 4 psi, invariance of X_0.
- Step 1: E(f) <= m(f)^2/I_* and both second-order expansions; they give <Th,h> <= <h,h> on X_0.
- Step 2: simple zeros; the truncation zeta satisfies a[zeta] = <zeta,zeta>, hence <zeta,zeta> <= <T zeta,zeta>. Equality forces T zeta = zeta, which contradicts zeta = 0 on (b, infinity).
- Step 3: change of variable, identity (3.1), strict monotonicity of rK'/K, the Lagrange identity and all boundary terms.
- Step 4: DP(psi) = T on X_0, the contraction, the formula for U_f and its L^3 difference, G >= S^T with equality at psi, and the parity bookkeeping for the exponents.
- Constants 2 pi and 4 pi^2, the normalization of U_*, the case psi <= 0 and general centres.

**Own computation** (`referee/ref.py`; ODE shooting, a different method from `check.py`; floating point)
- Identity (3.1): symbolic difference 0.
- psi_*(0) = 2.18886, S^T = 11.2614705.
- Eigenvalues of T above 0.12: 4.0000, 0.67005, 0.26340, 0.13959, with 0, 1, 2, 3 zeros. The shooting function at eigenvalue 1 is -0.397, so 1 is not an eigenvalue numerically.
- Four other starts (indicator, exp(-t), singular spike, far bump): the even-iterate error ratio approaches 0.670 and the odd-iterate energy error ratio 0.449 = 0.670^2, per double step.

**Remark (not a flaw).** That mu_2 is a universal number rests on uniqueness of psi_* (Theorem 3.2 of the paper).

**Prior art.** cloud/prior.py (GitHub, trackers, local arXiv copy) and four web searches found no earlier answer. Zenodo, the Palomar registry and Semantic Scholar were blocked and not searched. Novelty is therefore not certain. The texts of the related papers arXiv:2610.14529 and 2607.19091 were only searched for the word "iteration" (no hit); other web results were seen only as extracts.
