import Mathlib

namespace Swarm

open MvPolynomial

/-- Coefficient ring: real polynomials in `y_0, y_1, y_2, …` (only `y_1, y_2, …` are used). -/
abbrev Coef : Type := MvPolynomial ℕ ℝ

/-- `T` is a semistandard filling of the cells of `lam` (cells are pairs (row, column),
0-indexed) with entries in `Fin k`: weakly increasing along rows, strictly down columns. -/
def IsSSYT {k : ℕ} {lam : YoungDiagram} (T : lam.cells → Fin k) : Prop :=
  (∀ a b : lam.cells, a.1.1 = b.1.1 → a.1.2 ≤ b.1.2 → T a ≤ T b) ∧
  (∀ a b : lam.cells, a.1.1 < b.1.1 → a.1.2 = b.1.2 → T a < T b)

open Classical in
/-- The double (factorial) Schur polynomial
`s_lam(x_1,…,x_k; y) = ∑_T ∏_{(i,j) ∈ lam} (x_{T(i,j)} - y_{T(i,j)+j-i})`.
With 0-indexed entries, rows and columns the index of `y` is `T + 1 + j - i`; a semistandard
`T` has `T(i,j) ≥ i`, so the subtraction in `ℕ` is exact. If `lam` has more than `k` rows there
is no such `T` and the value is `0`. -/
noncomputable def doubleSchur (k : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin k) Coef :=
  ∑ T ∈ (Finset.univ : Finset (lam.cells → Fin k)).filter IsSSYT,
    ∏ c : lam.cells, (X (T c) - C (X ((T c : ℕ) + 1 + c.1.2 - c.1.1)))

/-- The substitution `α_j = y_{j+1} - y_j` for `j ≥ 1` (the variable `i` stands for `α_{i+1}`). -/
noncomputable def alphaSubst : MvPolynomial ℕ ℝ →ₐ[ℝ] Coef :=
  aeval fun i => (X (i + 2) - X (i + 1) : Coef)

/-- `f ≤ g` in the equivariant Schur order: `g - f` is a finite combination of double Schur
polynomials whose coefficients are polynomials in the `α_j` with nonnegative coefficients. -/
def EquivLE {k : ℕ} (f g : MvPolynomial (Fin k) Coef) : Prop :=
  ∃ c : YoungDiagram →₀ MvPolynomial ℕ ℝ, (∀ nu d, 0 ≤ (c nu).coeff d) ∧
    g - f = c.sum fun nu p => C (alphaSubst p) * doubleSchur k nu

/-- Conjecture 1.15 of arXiv:2607.03116 (equivariant Schur LPP inequality): for all `k` and all
partitions `lam, mu`, `s_lam s_mu ≤ s_{lam ∨ mu} s_{lam ∧ mu}` in the equivariant Schur order.
Join and meet of Young diagrams are union and intersection, i.e. rowwise max and min. -/
def Statement : Prop :=
  ∀ (k : ℕ) (lam mu : YoungDiagram),
    EquivLE (doubleSchur k lam * doubleSchur k mu)
      (doubleSchur k (lam ⊔ mu) * doubleSchur k (lam ⊓ mu))

theorem solution : Statement := by
  sorry

end Swarm
