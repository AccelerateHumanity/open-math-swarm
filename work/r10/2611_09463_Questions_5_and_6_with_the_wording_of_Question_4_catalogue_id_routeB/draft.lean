import Mathlib

namespace Swarm

open Set

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `f`, considered on the set `A`, preserves integer parts of distances. -/
def IsStepIsometryOn {X : Type*} [NormedAddCommGroup X] (A : Set X) (f : X → X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ⌊‖x - y‖⌋ = ⌊‖f x - f y‖⌋

/-- `f` on `A` agrees with a surjective affine isometry of `X`. -/
def ExtendsToAffineIsometry (A : Set X) (f : X → X) : Prop :=
  ∃ U : X ≃ᵃⁱ[ℝ] X, ∀ x ∈ A, f x = U x

/-- Property B: every almost surjective step-isometry on a dense set extends to a surjective
affine isometry. -/
def PropertyB : Prop :=
  ∀ (A : Set X) (f : X → X), Dense A → IsStepIsometryOn A f →
    (∃ δ : ℝ, 0 < δ ∧ ∀ y : X, ∃ x ∈ A, ‖f x - y‖ ≤ δ) → ExtendsToAffineIsometry X A f

/-- Property C: the same for step-isometries with dense image. -/
def PropertyC : Prop :=
  ∀ (A : Set X) (f : X → X), Dense A → IsStepIsometryOn A f →
    Dense (f '' A) → ExtendsToAffineIsometry X A f

/-- The weak* closure `E` of the set of extreme points of the closed dual unit ball. -/
noncomputable def extClosure : Set (WeakDual ℝ X) :=
  closure (Set.extremePoints ℝ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1))

/-- A resonant pair `(W, d)`: `W` is a nonempty relatively weak*-open subset of `E \ {0}`,
`d` is a continuous positive-integer function on `W`, homogeneous of degree `-1` along the
proportional points of `E`, and every continuous function on `E` that vanishes off `W` and is
homogeneous on `W` is evaluation at a point of `X`. -/
def IsResonantPair (W : Set (WeakDual ℝ X)) (d : WeakDual ℝ X → ℕ) : Prop :=
  W.Nonempty ∧ W ⊆ extClosure X \ {0} ∧
  (∃ O : Set (WeakDual ℝ X), IsOpen O ∧ W = extClosure X ∩ O) ∧
  ContinuousOn d W ∧ (∀ p ∈ W, 0 < d p) ∧
  (∀ p ∈ W, ∀ r : ℝ, r ≠ 0 → r • p ∈ extClosure X →
    r • p ∈ W ∧ (d p : ℝ) = |r| * d (r • p)) ∧
  (∀ f : WeakDual ℝ X → ℝ, ContinuousOn f (extClosure X) →
    (∀ p ∈ extClosure X \ W, f p = 0) →
    (∀ p ∈ W, ∀ r : ℝ, r • p ∈ W → f (r • p) = r * f p) →
    ∃ x : X, ∀ p ∈ extClosure X, f p = p x)

/-- Characterisation answering Questions 5 and 6 of arXiv:2611.09463 (with the wording of
Question 4): a real Banach space has Property B iff it has Property C iff it has no resonant
pair. -/
def Statement.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (PropertyB X ↔ ¬ ∃ W d, IsResonantPair X W d) ∧
    (PropertyC X ↔ ¬ ∃ W d, IsResonantPair X W d)

theorem solution.{u} : Statement.{u} := by
  sorry

end Swarm
