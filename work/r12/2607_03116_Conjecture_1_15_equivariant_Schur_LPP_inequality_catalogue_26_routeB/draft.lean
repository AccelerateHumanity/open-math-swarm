import Mathlib

namespace Swarm

open MvPolynomial

/-- Coefficient ring: polynomials over `ℝ` in the variables `y_0, y_1, y_2, …`
(only `y_1, y_2, …` are ever used). -/
abbrev Coef : Type := MvPolynomial ℕ ℝ

/-- The cells of a partition `lam` with at most `k` rows (0-indexed rows and columns). -/
abbrev Cell {k : ℕ} (lam : Fin k → ℕ) : Type := (i : Fin k) × Fin (lam i)

/-- A filling of the cells is a semistandard Young tableau: rows weakly increase and
columns strictly increase. -/
def IsSSYT {k : ℕ} {lam : Fin k → ℕ} (T : Cell lam → Fin k) : Prop :=
  (∀ a b : Cell lam, a.1 = b.1 → (a.2 : ℕ) ≤ b.2 → T a ≤ T b) ∧
  (∀ a b : Cell lam, a.1 < b.1 → (a.2 : ℕ) = b.2 → T a < T b)

open Classical in
/-- The double (factorial) Schur polynomial
`s_lam(x_1,…,x_k; y) = ∑_T ∏_{(i,j)} (x_{T(i,j)} - y_{T(i,j)+j-i})`.
With 0-indexed entries, rows and columns the index of `y` is `T + 1 + j - i`
(for a semistandard `T` one has `i ≤ T(i,j)`, so the subtraction in `ℕ` is exact). -/
noncomputable def doubleSchur {k : ℕ} (lam : Fin k → ℕ) : MvPolynomial (Fin k) Coef :=
  ∑ T ∈ (Finset.univ : Finset (Cell lam → Fin k)).filter IsSSYT,
    ∏ c : Cell lam, (X (T c) - C (X ((T c : ℕ) + 1 + (c.2 : ℕ) - (c.1 : ℕ))))

/-- Substitution `α_{i+1} ↦ y_{i+2} - y_{i+1}` (`i = 0, 1, …`), i.e. `α_j = y_{j+1} - y_j`, `j ≥ 1`. -/
noncomputable def alphaSubst : MvPolynomial ℕ ℝ →ₐ[ℝ] Coef :=
  aeval fun i => (X (i + 2) - X (i + 1) : Coef)

/-- `f ≤_s^equiv g`: `g - f` is a finite combination of double Schur polynomials of partitions
with at most `k` rows whose coefficients are polynomials in the `α_i` with nonnegative
real coefficients. -/
def EquivLE {k : ℕ} (f g : MvPolynomial (Fin k) Coef) : Prop :=
  ∃ (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → MvPolynomial ℕ ℝ),
    (∀ nu ∈ S, Antitone nu) ∧ (∀ nu ∈ S, ∀ d, 0 ≤ (c nu).coeff d) ∧
    g - f = ∑ nu ∈ S, C (alphaSubst (c nu)) * doubleSchur nu

/-- Conjecture 1.15 of arXiv:2607.03116 (equivariant Schur LPP inequality): for all `k` and all
partitions `lam, mu` with at most `k` parts,
`s_lam s_mu ≤_s^equiv s_{lam ∨ mu} s_{lam ∧ mu}` (join and meet are taken entrywise). -/
def Statement : Prop :=
  ∀ (k : ℕ) (lam mu : Fin k → ℕ), Antitone lam → Antitone mu →
    EquivLE (doubleSchur lam * doubleSchur mu) (doubleSchur (lam ⊔ mu) * doubleSchur (lam ⊓ mu))

theorem solution : Statement := by
  sorry

end Swarm
