import Mathlib

namespace Swarm

open MeasureTheory
open scoped ENNReal

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The curl of a (differentiable) vector field on `ℝ³`. -/
noncomputable def curl (φ : E3 → E3) (x : E3) : E3 :=
  let d : Fin 3 → Fin 3 → ℝ := fun i j => (fderiv ℝ φ x (EuclideanSpace.single i 1)) j
  !₂[d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

/-- `v` is the distributional curl of `u`. -/
def IsWeakCurl (u v : E3 → E3) : Prop :=
  ∀ φ : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, inner ℝ (u x) (curl φ x) = ∫ x, inner ℝ (v x) (φ x)

/-- The critical exponent `p* = 3p/(3-p)`. -/
noncomputable def star (p : ℝ) : ℝ := 3 * p / (3 - p)

/-- The field `u` lies in `D^{1,p}(curl; ℝ³)` and `v` is its curl. -/
def HasCurl (p : ℝ) (u v : E3 → E3) : Prop :=
  MemLp u (ENNReal.ofReal (star p)) ∧ MemLp v (ENNReal.ofReal p) ∧ IsWeakCurl u v

/-- `inf_{curl w = 0} ∫ |u+w|^{p*}`, over `w ∈ D^{1,p}(curl; ℝ³)`. -/
noncomputable def gaugeInf (p : ℝ) (u : E3 → E3) : ℝ :=
  sInf {r | ∃ w : E3 → E3, HasCurl p w 0 ∧ r = ∫ x, ‖u x + w x‖ ^ star p}

/-- The Sobolev-curl constant restricted to a class `C` of fields. -/
noncomputable def curlConst (p : ℝ) (C : Set (E3 → E3)) : ℝ :=
  sInf {r | ∃ u v : E3 → E3, u ∈ C ∧ HasCurl p u v ∧ ¬ v =ᵐ[volume] 0 ∧
    r = (∫ x, ‖v x‖ ^ p) / gaugeInf p u ^ (p / star p)}

/-- Distance to the symmetry axis. -/
noncomputable def rho (x : E3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Toroidal fields `a(ρ,z) e_θ`. -/
def Toroidal : Set (E3 → E3) :=
  {u | ∃ a : ℝ → ℝ → ℝ, ∀ᵐ x : E3,
    u x = (a (rho x) (x 2) / rho x) • !₂[-x 1, x 0, 0]}

/-- Poloidal fields `b(ρ,z) e_ρ + c(ρ,z) e_3`. -/
def Poloidal : Set (E3 → E3) :=
  {u | ∃ b c : ℝ → ℝ → ℝ, ∀ᵐ x : E3,
    u x = (b (rho x) (x 2) / rho x) • !₂[x 0, x 1, 0] + c (rho x) (x 2) • !₂[0, 0, 1]}

/-- Ordering part of Question 9.2 of J. Mederski, "Critical curl extremals and the hyperbolic
plane", arXiv:2610.41804: the toroidal constant is the smaller one for `3/2 < p < 3` and the
poloidal constant is the smaller one for `1 < p < 3/2`. (The question whether a restricted class
attains the unrestricted constant at `p = 2` or `p = 6/5` is not part of this statement.) -/
def Statement : Prop :=
  (∀ p : ℝ, 3 / 2 < p → p < 3 → curlConst p Toroidal < curlConst p Poloidal) ∧
  (∀ p : ℝ, 1 < p → p < 3 / 2 → curlConst p Poloidal < curlConst p Toroidal)

theorem solution : Statement := by
  sorry

end Swarm
