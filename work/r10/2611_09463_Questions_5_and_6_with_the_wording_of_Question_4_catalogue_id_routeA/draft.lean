import Mathlib

namespace Swarm

universe u

/-- `f : A → X` is a step-isometry: it preserves the integer part of all distances. -/
def IsStepIsometry {X : Type*} [NormedAddCommGroup X] (A : Set X) (f : A → X) : Prop :=
  ∀ x y : A, ⌊‖(x : X) - y‖⌋ = ⌊‖f x - f y‖⌋

/-- `f` is almost surjective: for some `δ > 0` every point of `X` is within `δ` of the image. -/
def IsAlmostSurjective {X : Type*} [NormedAddCommGroup X] (A : Set X) (f : A → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ y : X, ∃ x : A, ‖f x - y‖ ≤ δ

/-- `f` extends to a surjective affine isometry of `X`. -/
def Extends {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Set X) (f : A → X) : Prop :=
  ∃ g : X ≃ᵃⁱ[ℝ] X, ∀ a : A, g a = f a

/-- Property B: every almost surjective step-isometry on a dense set extends. -/
def PropertyB (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (A : Set X) (f : A → X), Dense A → IsStepIsometry A f → IsAlmostSurjective A f → Extends A f

/-- Property C: every step-isometry with dense image on a dense set extends. -/
def PropertyC (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (A : Set X) (f : A → X), Dense A → IsStepIsometry A f → DenseRange f → Extends A f

/-- The weak-star closure `E` of the extreme points of the dual unit ball. -/
noncomputable def extClosure (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Set (WeakDual ℝ X) :=
  closure (Set.extremePoints ℝ {φ : WeakDual ℝ X | ‖WeakDual.toStrongDual φ‖ ≤ 1})

/-- Condition (4) of Theorem 1: a nonempty symmetric set `Z` of nonzero functionals on lines
meeting `E \ {0}`, each an integer multiple of every nonzero element of `E` on its line, with
`{φ ∈ E | nφ ∈ Z}` relatively open in `E` for `n ≥ 1`, such that every continuous homogeneous
function on `E` that vanishes off the lines meeting `Z` comes from `X`. -/
def HasIntegralSet (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ Z : Set (WeakDual ℝ X), Z.Nonempty ∧ (0 : WeakDual ℝ X) ∉ Z ∧ (∀ ζ ∈ Z, -ζ ∈ Z) ∧
    (∀ ζ ∈ Z, ∃ φ ∈ extClosure X, ∃ c : ℝ, ζ = c • φ) ∧
    (∀ ζ ∈ Z, ∀ φ ∈ extClosure X, φ ≠ 0 → ∀ c : ℝ, ζ = c • φ → ∃ k : ℤ, c = k) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ O : Set (WeakDual ℝ X), IsOpen O ∧
      {φ | φ ∈ extClosure X ∧ (n : ℝ) • φ ∈ Z} = O ∩ extClosure X) ∧
    (∀ f : WeakDual ℝ X → ℝ, ContinuousOn f (extClosure X) →
      (∀ φ ∈ extClosure X, ∀ c : ℝ, c • φ ∈ extClosure X → f (c • φ) = c * f φ) →
      (∀ φ ∈ extClosure X, (¬ ∃ c : ℝ, c • φ ∈ Z) → f φ = 0) →
      ∃ x : X, ∀ φ ∈ extClosure X, f φ = φ x)

/-- Proposed answer to Questions 5 and 6 of arXiv:2611.09463 (Problems 5.2 and 5.3 of Šemrl):
a real Banach space has Property B, equivalently Property C, iff there is no such set `Z`. -/
def Statement : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (PropertyB X ↔ ¬ HasIntegralSet X) ∧ (PropertyC X ↔ ¬ HasIntegralSet X)

theorem solution : Statement.{u} := by
  sorry

end Swarm
