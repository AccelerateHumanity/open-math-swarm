# The question in Remark 3.8 of "ℓ¹-Bounded Sets": every H_E is properly contained in some H_R

**Source.** C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536v1, Remark 3.8.

**Definitions (from the paper).** H is a separable infinite-dimensional complex Hilbert space. A Riesz basis is the
image of an orthonormal basis under a bounded invertible operator of H onto H. For a Riesz basis E = (e_n),
H_E = { x ∈ H : Σ_n |⟨x,e_n⟩| < ∞ }.

**Question.** For any Riesz basis E, can we find another Riesz basis R such that H_E ⊊ H_R?

**Answer.** Yes. Index E by n = 0, 1, 2, … and put

    r_n = e_n − ½ e_{⌊n/2⌋}.

(In the paper, Theorem 4.12(c) gets this conclusion only under the hypothesis that ℓ¹-bounded sets are closed under
finite unions, which the authors conjecture to be false. No such hypothesis is used here.)

## Proof

Write e_n = T b_n with (b_n) an orthonormal basis and T bounded and invertible.

*R is a Riesz basis.* The vectors b'_m = (b_{2m} + b_{2m+1})/√2 are orthonormal, so J b_m = b'_m defines an isometry J.
Let W = J*/√2. Then ‖W‖ ≤ 1/√2 < 1, and ⟨b_m, W b_n⟩ = ⟨J b_m, b_n⟩/√2 is ½ if m = ⌊n/2⌋ and 0 otherwise, so
W b_n = ½ b_{⌊n/2⌋}. By the Neumann series I − W is invertible, and r_n = T(I − W) b_n.

*Halving preserves sums.* Every m ≥ 0 equals ⌊n/2⌋ for exactly two n, namely 2m and 2m+1. Hence if Σ c_n converges
absolutely, so does Σ ½ c_{⌊n/2⌋}, with the same sum.   (1)

*H_E ⊆ H_R.* Let c_n = ⟨x,e_n⟩. Then ⟨x,r_n⟩ = c_n − ½ c_{⌊n/2⌋}, so by (1) applied to |c_n|,
Σ|⟨x,r_n⟩| ≤ 2 Σ|c_n|.

*The inclusion is proper.* Let x be the element of the dual basis of R with ⟨x,r_n⟩ = 1 for n = 1 and 0 otherwise.
Then x ∈ H_R. If x were in H_E, then Σ c_n would converge absolutely, and (1) would give
1 = Σ⟨x,r_n⟩ = Σ c_n − Σ ½ c_{⌊n/2⌋} = 0, a contradiction. ∎

**The witness explicitly.** Its coefficients are c_0 = 0 and c_n = 2^{−⌊log₂ n⌋} for n ≥ 1. The 2^k indices with
⌊log₂ n⌋ = k contribute 1 to Σ|c_n| and 2^{−k} to Σ|c_n|², so (c_n) is in ℓ² (squared norm 2) but not in ℓ¹.

**Consequence.** Iterating gives an infinite strictly increasing chain H_E ⊊ H_{R_1} ⊊ H_{R_2} ⊊ …; in particular no
space H_E is maximal under inclusion. (This iteration is not a separate Lean statement.)

## Relation to earlier work

The question asks for an operator S that is invertible on ℓ², maps ℓ¹ into ℓ¹, and has S⁻¹ℓ¹ ⊄ ℓ¹. Operators of this
kind were already known: R. Tessera (arXiv:0910.3285; Monatsh. Math. 164 (2011) 115–118) showed that I − M, with M the
convolution by the uniform measure on the generators and inverses of the free group F_2, is bounded on ℓ¹ and
invertible on ℓ², while its inverse is not bounded on ℓ¹. This rests on Kesten's theorem. By the closed graph theorem,
S⁻¹ℓ¹ ⊆ ℓ¹ would force S⁻¹ to be bounded on ℓ¹, so Tessera's operator also answers the question. We found no place
where this link to Remark 3.8 is made. The example above is a rooted binary tree version, which needs only the Neumann
series. So the new part is the answer to the question with an elementary explicit R, not the existence of such
operators.

## Verification

- `solution.lean` (Lean 4, Mathlib): the definitions, `Statement`, the theorem `explicit` (the formula for r_n works for
  every Riesz basis E), and `solution : Statement`. It is accepted by our checker, with axioms propext,
  Classical.choice and Quot.sound only.
- `check.py`: truncations to 4, …, 1024 coordinates. The ℓ¹ norm of c grows by 1 at each doubling, the squared ℓ² norm
  tends to 2, the image has ℓ¹ norm 1, and the singular values stay in [1 − 1/√2, 1 + 1/√2].

## What remains uncertain

The mathematics is checked by Lean. Priority is less certain: web and GitHub searches found no earlier answer to
Remark 3.8, but Zenodo, the Palomar registry and Semantic Scholar could not be opened, some GitHub queries hit a rate
limit, and the published journal version of the paper was not seen. Tessera's paper was read in its arXiv version; the
journal reference comes from a search extract.

## References

- C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536 (2023).
- R. Tessera, *The inclusion of the Schur algebra in B(ℓ²) is not inverse-closed*, arXiv:0910.3285 (2009);
  Monatsh. Math. 164 (2011), 115–118.
- H. Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354 (cited through Tessera).
