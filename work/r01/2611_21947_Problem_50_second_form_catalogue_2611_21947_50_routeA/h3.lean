import Mathlib
open scoped RealInnerProductSpace
open Filter Topology
namespace Swarm
abbrev E := EuclideanSpace ℝ (Fin 3)
def sg (b : Bool) : ℝ := if b then 1 else -1
lemma inner3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
structure Cert (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) :
    Prop where
  lam0 : ∀ i, 0 ≤ lam i
  mu0 : ∀ i, 0 ≤ mu i
  lam1 : ∑ i, lam i = 1
  mu1 : ∑ i, mu i = 1
  hu : ∀ i, ‖u i‖ = 1
  hx : ∀ i, ‖x i‖ = r
  hux : ∀ i j, |⟪x j, u i⟫| ≤ 1
  dec : ∀ a b, ∑ j, mu j * (x j a * x j b) = r^2 * ∑ i, lam i * (u i a * u i b)
