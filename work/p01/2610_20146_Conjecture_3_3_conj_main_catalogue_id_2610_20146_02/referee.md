# Referee report: arXiv:2610.20146, Conjecture 3.3 (with Conj. 3.2, Prop. 3.1)

**Verdict: not refuted.** I re-derived every step by hand and found no gap that is not routine. The result is a paper proof; the Lean file is only partial (2 `sorry`s).

## Statement
Compared with the text of the paper (v1). Two readings by the claim are needed:
- D = X \ V_reg. Section 3.1.1 prints X \ X_reg, but the introduction, 5.2.3 and the S_3 generators (nu_1 d/dnu_1) use X \ V_reg. This reading is right.
- W essential. The paper does not state it. For V^W != 0 the field d_xi (xi in V^W) is a nonzero log field sent to 0, so part (i) as printed fails. This is a degenerate defect of the statement, not a refutation of its intended content.
- Gau(W) is, in the paper, the image of the morphism T_X(-log D) -> O_X (x) CS extending G(z). Such a morphism is determined by its restriction to V_reg (the target is torsion-free), so the claim's formula is forced up to the normalisation of G(z), which the paper fixes in its introduction. Part (ii) is therefore close to definitional once Conj. 3.2 and Prop. 3.1 are known.

## Steps
1. *Regularity of v(alpha)/alpha.* v preserves (h_1...h_k); modulo the prime (h_i) this gives v(h_i) in (h_i). alpha_s is a unit times a monomial, since its divisor is supported on D. Correct. For log v the class chi_{H'_s}(v) is 0 and f_s is regular, so D_v is in F for any normalisation kappa_s. D_v is O-linear in v, so it is in j_*J.
2. *Injectivity of rho.* The representation on C(V)[c] (x) CW is well defined: normal form, [hbar v, r] = hbar v(r) acts as 0 and H_v commutes with coefficients, w H_v w^{-1} = H_{wv}, and [H_i, H_j] = 0. It kills hbar R and R D_v, and f w . 1 = f w. Correct.
3. *Surjectivity.* x f w = f w (w^{-1}xw) + hbar(...)w + c sum f_s (s(f)-f) s w; f_s has at most a simple pole along H'_s, and s(f)-f vanishes there; J is W-stable. Correct.
4. *Conclusion.* Injective iff the alpha_s span V^*, i.e. V^W = 0. Correct.

## Remarks (not flaws)
- The chi normalisation for non-real W does not matter. With the literal f_s in chi(v), steps 1 to 3 go through unchanged.
- The write-up uses H°/(H°J + hbar H°). If H°_{0,c} is instead read as the image of H° in R/hbar R (Lemma 2.1), the same proof works with H° ∩ hbar R in place of hbar H°: the representation kills all of hbar R, and the hbar-term in step 3 lies in H° ∩ hbar R. One sentence on this should be added.

## Computations (referee/check.py, own code)
- [H_xi, H_eta] = 0 to about 1e-16 (relative) at a random point for S_3, S_4, G(3,1,2), G(4,2,2), G(3,1,3), B_3, G_4; the rank of the alpha_s is dim V exactly in the essential cases.
- A_3, chart of a maximal nested flag: all <t_k d_k, dlog alpha> are regular at the deepest point; d/dt_3 has a pole only along H'_12; f_s(s(f)-f) is regular there for the coordinate functions and s = s_12.

## Lean
draft.lean compiles here with exactly two `sorry` warnings (`geometric_input`, `rho_surjective`). I skimmed the definitions and found no mismatch, but did not verify that the chart model of X is faithful.

## Prior art
- prior.py: only lefttosolve2/open-math-agents. In local copies of the PRs I read part of the files of 207887 (S_3 chart gluing, Lemma 4.1); for 130345, 130355, 183273 and 214883 I only listed file names. I could not open issue 198937; its title says the general conjecture is omitted.
- Three web searches (extracts only) found no proof or disproof.
- Not reachable: Zenodo, Palomar, Semantic Scholar. Aguirre's thesis was not read.
