import Mathlib

namespace Swarm

open Topology

universe u

/-- `f : A → X` is a step-isometry: it preserves the integer part of all distances. -/
def IsStepIsometry {X : Type*} [NormedAddCommGroup X] (A : Set X) (f : A → X) : Prop :=
  ∀ x y : A, ⌊‖(x : X) - y‖⌋ = ⌊‖f x - f y‖⌋

/-- `f` is almost surjective: every point of `X` is within a fixed `δ > 0` of the image. -/
def IsAlmostSurjective {X : Type*} [NormedAddCommGroup X] (A : Set X) (f : A → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, ∃ x : A, ‖f x - y‖ ≤ δ

/-- `f` extends to a surjective affine isometry of `X`. -/
def ExtendsToAffineIsometry {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (f : A → X) : Prop :=
  ∃ g : X ≃ᵃⁱ[ℝ] X, ∀ a : A, g a = f a

/-- Property B of Šemrl. -/
def PropertyB (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (A : Set X) (f : A → X), Dense A → IsStepIsometry A f → IsAlmostSurjective A f →
    ExtendsToAffineIsometry A f

/-- Property C of Šemrl. -/
def PropertyC (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (A : Set X) (f : A → X), Dense A → IsStepIsometry A f → DenseRange f →
    ExtendsToAffineIsometry A f

/-- The weak-star closure of the set of extreme points of the dual unit ball. -/
noncomputable def extClosure (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (WeakDual ℝ X) :=
  closure (Set.extremePoints ℝ {φ : WeakDual ℝ X | ‖WeakDual.toStrongDual φ‖ ≤ 1})

/-- An integral weight: a nonempty relatively open `N ⊆ K \ {0}`, saturated under scaling inside
`K`, with an inversely homogeneous positive integer valued `m` that locally divides its value, such
that every continuous homogeneous function on `K` vanishing off `N` comes from `X`. -/
def HasIntegralWeight (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (N : Set (WeakDual ℝ X)) (m : WeakDual ℝ X → ℕ),
    N.Nonempty ∧ (0 : WeakDual ℝ X) ∉ N ∧
    (∃ O : Set (WeakDual ℝ X), IsOpen O ∧ N = O ∩ extClosure X) ∧
    (∀ φ ∈ N, 0 < m φ) ∧
    (∀ φ ∈ N, ∀ r : ℝ, r ≠ 0 → r • φ ∈ extClosure X →
      r • φ ∈ N ∧ (m φ : ℝ) = |r| * m (r • φ)) ∧
    (∀ φ ∈ N, ∀ᶠ ψ in 𝓝[N] φ, m ψ ∣ m φ) ∧
    (∀ f : WeakDual ℝ X → ℝ, ContinuousOn f (extClosure X) →
      (∀ φ ∈ extClosure X, ∀ r : ℝ, r • φ ∈ extClosure X → f (r • φ) = r * f φ) →
      (∀ φ ∈ extClosure X, φ ∉ N → f φ = 0) →
      ∃ x : X, ∀ φ ∈ extClosure X, f φ = φ x)

/-- Answer to Questions 5 and 6 of arXiv:2611.09463 (Problems 5.2 and 5.3 of Šemrl): a real Banach
space has Property B, equivalently Property C, iff it carries no integral weight. -/
def Statement : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (PropertyB X ↔ ¬ HasIntegralWeight X) ∧ (PropertyC X ↔ ¬ HasIntegralWeight X)

theorem solution : Statement.{u} := by
  sorry

end Swarm
