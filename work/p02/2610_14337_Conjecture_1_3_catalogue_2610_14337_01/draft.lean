import Mathlib

namespace Swarm

open MeasureTheory ProbabilityTheory

/-- Euclidean distance between two points of the unit cube `[0,1]^d`,
represented as functions `Fin d → unitInterval`. -/
noncomputable def cubeDist {d : ℕ} (x y : Fin d → unitInterval) : ℝ :=
  Real.sqrt (∑ k, ((x k : ℝ) - (y k : ℝ)) ^ 2)

/-- A perfect matching of `Fin n`, encoded as a fixed-point-free involution:
`i` is paired with `σ i`. -/
def IsPerfectMatching {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, σ (σ i) = i) ∧ ∀ i, σ i ≠ i

/-- The minimum total length `H_n` of a perfect matching of the points
`X 0, …, X (n-1)`; each pair `{i, σ i}` is counted once (hence the factor `1/2`). -/
noncomputable def minMatchingCost {n d : ℕ} (X : Fin n → Fin d → unitInterval) : ℝ :=
  ⨅ σ : {σ : Equiv.Perm (Fin n) // IsPerfectMatching σ},
    (1 / 2 : ℝ) * ∑ i, cubeDist (X i) (X (σ.1 i))

/-- Conjecture 1.3 of S. Feng, "Variance Bounds for Minimum Perfect Matching Problem by
Random Walk on Multinomial Distribution" (arXiv:2610.14337): for `n` i.i.d. uniform points
in `[0,1]^d` (`d ≥ 2`, `n` positive and even), the variance of the minimum perfect matching
cost is at most `C n^{1-2/d}`, with `C` independent of `n` and `d`.  The sample space is
`(([0,1])^d)^n` with the product of Lebesgue measures. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ d n : ℕ, 2 ≤ d → 0 < n → Even n →
    variance (fun X : Fin n → Fin d → unitInterval => minMatchingCost X) volume
      ≤ C * (n : ℝ) ^ (1 - 2 / (d : ℝ))

theorem solution : Statement := by
  sorry

end Swarm
