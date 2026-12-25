# Referee report: Conjecture 6.5 of arXiv:2607.18746

**Result: not refuted.** Every step was re-derived by hand and holds. One deep input is taken from the literature
(Shimozono-Yu, arXiv:2106.13922, Theorem 1.9), used only for the sign of the coefficients.

## Statement
Compared with v2 (24 Oct 2026), Conjecture 6.5: it matches. The paper does not spell out its conventions; those used are
(1.3), (1.4), (1.10), (1.13) of Shimozono-Yu, and they reproduce the paper's displayed formula for u = 2143.

## Steps
- Lemma 1: exchange identity, invariance, idempotence, e_h D_i f = p_i((e_h/x_i) f), and the y-variable form (hence braid relations): correct.
- Lemma 2: p_v x^mu = L_{v mu} for mu dominant, through minimal coset representatives: correct.
- Lemma 3: p_i preserves degree <= m in each variable; at beta = 0 the matrix is unitriangular (dominance order of the sorted
  exponent, then number of ascending pairs); homogeneity gives block triangularity in |a|. Determinant +-1: correct.
- Lemma 4: the first h values are eventually affine with slopes alpha_j; sorting gives a dominant code; G_sigma = x^code for
  dominant sigma, by downward induction inside S_n: correct. Negative entries of zeta cause no problem.
- Lemma 5: multipliers move right with fixed g_v; the block expansion is finite; x^{Na} commutes with block operators;
  Na+delta is dominant for large N; the Demazure product is applied correctly.
- Section 3: L_{c+k1} = e_h^k L_c, uniqueness of the expansion and eventual distinctness of indices give both
  N gamma_j + delta_j >= 0 and d_j in Z_{>=0}[beta].
- Positivity: Theorem 1.9 is indeed printed without beta, while Reiner-Yong's Conjecture 1.13 has beta^(#boxes - l(w)).
  The argument by specialising to beta = 1 is valid, since the L_a remain a Z-basis there. The proof of Theorem 1.9 itself was not re-checked.

## Computation (referee/check.py, own code, beta explicit)
- Grothendieck polynomials from the operators equal the 0-Hecke pipe-dream sum in 29 cases.
- The affine pattern was read off from direct expansions, without the claimant's algorithm, and persists with positive constant
  coefficients and constant beta exponents: 24/24 codes of S_4 (N = 2..6); 512/512 affine families N alpha + zeta, h = 3 (N = 4..6);
  23/23 selected codes of length 4 (N = 2..4).
- verify.py was re-run: `4 6` gives 20 codes, 0 failures; `5 3` gives 115 codes, 0 failures, worst threshold N = 2, as claimed.

## Prior art
No earlier proof found by web searches, the tracker lookup, a later paper citing the source (arXiv:2611.18973, text searched), or the
source author's public Mathematica package repository. The latest arXiv version still states it as a conjecture.
Not searched: Zenodo, the Palomar registry, Semantic Scholar (blocked). GitHub issue search was partly rate-limited.

## Remarks (not flaws)
- The proof is a close adaptation of the paper's proof of Theorem 6.1.
- The Lean file states the theorem but leaves it as `sorry`; it is not a formal proof. It was read, not compiled, here.
