import Mathlib

namespace Swarm

open Set Filter

/-- A convex body in `ℝⁿ`: a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `BMLe K L μ`: there are an affine bijection `a`, a vector `t` and the ratio `μ > 0` with
`L ⊆ a(K) ⊆ t + μ L`; the Banach–Mazur distance `d_BM(K,L)` is the infimum of such `μ`
(Definition 1 of arXiv:2611.21947). -/
def BMLe {n : ℕ} (K L : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ a : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ t : EuclideanSpace ℝ (Fin n), L ⊆ a '' K ∧ a '' K ⊆ (fun x => t + μ • x) '' L

/-- The Euclidean unit ball `B` of `ℝⁿ`. -/
noncomputable def ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1

/-- The `k`-dimensional simplex `T^k = {y ∈ ℝᵏ : y ≥ 0, ∑ yᵢ ≤ 1}` (any simplex is an affine
image of it, and `d_BM` is affine invariant). -/
def simplexT (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- arXiv:2611.21947, Problem 52 (first question): there is a sequence `k_n → ∞` such that,
for every `α > 0` there is `D` with: whenever `C ∈ Cⁿ` has `d_BM(C,B) ≥ α n`, some
`k_n`-dimensional affine image `C'` of `C` (a convex body in `ℝ^{k_n}`) has `d_BM(C',T^{k_n}) ≤ D`. -/
def Statement : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ α : ℝ, 0 < α → ∃ D : ℝ, ∀ n : ℕ, ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsConvexBody C → (∀ μ, BMLe C (ball n) μ → α * n ≤ μ) →
      ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k n)),
        IsConvexBody (A '' C) ∧ BMLe (A '' C) (simplexT (k n)) D

/-- Proof outline in writeup.md (Minkowski-asymmetry contact data, Caro–Wei, diagonally
dominant matrix inverse).  Not formalized: it needs John's theorem, the bound
`d_BM(K,B) ≤ √(n·as(K))` of Brandenberg–González Merino–Grundbacher, and the
optimal-containment criterion of Brandenberg–König, none of which is in Mathlib. -/
theorem solution : Statement := by
  sorry

end Swarm
