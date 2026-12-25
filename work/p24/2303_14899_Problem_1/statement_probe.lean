import Mathlib

/-! DRAFT: only the statement is final; the proof is missing (see `writeup.md`). -/

open Filter Topology

namespace Swarm

/-- The point of the Euclidean plane with the given integer coordinates. -/
noncomputable def toPlane (z : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => (z i : ℝ))

/-- A convex lattice polygon: the set of lattice points of a convex body `K` (compact, convex,
with interior points), whose convex hull is two-dimensional (has interior points). -/
def IsConvexLatticePolygon (P : Set (Fin 2 → ℤ)) : Prop :=
  (∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    P = toPlane ⁻¹' K) ∧
  (interior (convexHull ℝ (toPlane '' P))).Nonempty

/-- Unimodular equivalence: `Q = A P + t` with `A ∈ GL(2, ℤ)` and `t ∈ ℤ²`. -/
def UnimodularEquiv (P Q : Set (Fin 2 → ℤ)) : Prop :=
  ∃ (A : GL (Fin 2) ℤ) (t : Fin 2 → ℤ),
    Q = (fun x => (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec x + t) '' P

/-- The class of `P`: all sets of lattice points equivalent to `P`. -/
def equivClass (P : Set (Fin 2 → ℤ)) : Set (Set (Fin 2 → ℤ)) := {Q | UnimodularEquiv P Q}

/-- `κ(R)`: the number of different classes of convex lattice polygons contained in the closed
disc of radius `R` centred at the origin. -/
noncomputable def kappa (R : ℝ) : ℕ :=
  Set.ncard (equivClass '' {P | IsConvexLatticePolygon P ∧
    toPlane '' P ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R})

/-- Problem 1 of Liu, Zhang and Cai, "Classification and enumeration of lattice polygons in a
disc" (arXiv:2303.14899), answered: the limit of `R^(-2/3) log κ(R)` as `R → ∞` exists, and it
equals `6π (ζ(3) / (4 ζ(2)))^(1/3)`. -/
def Statement : Prop :=
  Tendsto (fun R : ℝ => R ^ (-(2 : ℝ) / 3) * Real.log (kappa R)) atTop
    (𝓝 (6 * Real.pi * ((riemannZeta 3).re / (4 * (riemannZeta 2).re)) ^ ((1 : ℝ) / 3)))

theorem solution : Statement := by
  sorry

end Swarm

namespace Swarm
example : UnimodularEquiv {0} {0} := ⟨1, 0, by ext x; simp⟩
#check @Statement
end Swarm
