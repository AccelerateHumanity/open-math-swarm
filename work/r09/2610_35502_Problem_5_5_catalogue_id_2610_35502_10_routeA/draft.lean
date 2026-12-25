import Mathlib

namespace Swarm

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The side length `(k_1 ⋯ k_n)^{-2}` of the squares of generation `n`
(`K j` is the paper's `k_{j+1}`). -/
noncomputable def side (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((K j : ℝ) ^ 2)⁻¹

/-- The lower left corners of the squares of generation `n`: in generation `n + 1` each corner `p`
is replaced by the points `p + side K n • (a / k, b / k)`, `0 ≤ a, b ≤ k - 1`, `k = K n`. -/
def corners (K : ℕ → ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | n + 1 => {q | ∃ p ∈ corners K n, ∃ a < K n, ∃ b < K n,
      q = (p.1 + side K n * ((a : ℝ) / K n), p.2 + side K n * ((b : ℝ) / K n))}

/-- The iterated grid `G_n(K)`: the union of the closed squares of side `side K n` whose lower left
corners are the points of `corners K n`. -/
noncomputable def grid (K : ℕ → ℕ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ p ∈ corners K n, Set.Icc p.1 (p.1 + side K n) ×ˢ Set.Icc p.2 (p.2 + side K n)

/-- Favard length: the average over the directions `θ ∈ [0, π]` of the length of the orthogonal
projection to the line spanned by `(cos θ, sin θ)`. -/
noncomputable def favard (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi,
    volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' E)

/-- Problem 5.5 of the survey "Favard length and rectifiability" (arXiv:2610.35502), read as a
yes/no question and answered yes: there is a function `f` with `f n → 0` such that
`Fav (G_n(K)) ≤ f n` for every sequence `K` of integers `≥ 2` and every `n`. -/
def Statement : Prop :=
  ∃ f : ℕ → ℝ≥0∞, Tendsto f atTop (𝓝 0) ∧
    ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) → ∀ n, favard (grid K n) ≤ f n

theorem solution : Statement := by
  sorry

end Swarm
