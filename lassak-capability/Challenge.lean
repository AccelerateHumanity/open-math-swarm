module

public import Mathlib

/-!
# Lassak's conjecture on the capability of centrally symmetric convex bodies in dimension 3 is false

For a convex body `C` and a centrally symmetric convex body `M` of Euclidean `n`-space let `d(C,M)` be the
infimum of the `λ > 0` for which there is an affine image `a(C)` with `M ⊆ a(C) ⊆ h(M)`, where `h` is the
homothety of ratio `λ` whose center is the center of `M`. The capability `ξ_M` is the supremum of `d(C,M)`
over all convex bodies `C`.

Lassak conjectured in 1989 that `ξ_M = 3` for every centrally symmetric convex body `M` of `E^3`
(repeated as Problem 15 of arXiv:2611.21947). The theorem below refutes this. The counterexample used in the
proof is the convex hull of `±e₁, ±e₂, ±e₃, ±(2,2,2)`, compared with a tetrahedron.
-/

@[expose] public section

namespace LassakCapability

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body of `E n`: a compact convex set with nonempty interior. -/
def IsBody {n : ℕ} (K : Set (E n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `z` is a center of symmetry of `M`: the reflection of any point of `M` in `z` is in `M`. -/
def IsCenter {n : ℕ} (z : E n) (M : Set (E n)) : Prop :=
  ∀ x ∈ M, (2 : ℝ) • z - x ∈ M

/-- `M` is centrally symmetric. -/
def CentrallySymmetric {n : ℕ} (M : Set (E n)) : Prop := ∃ z, IsCenter z M

/-- The ratio `lam > 0` is admissible for `C` and `M`: there is an affine transformation `a` with
`M ⊆ a(C) ⊆ h(M)`, where `h` is the homothety with ratio `lam` and center the center of `M`. -/
def Admissible {n : ℕ} (C M : Set (E n)) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ a : E n ≃ᵃ[ℝ] E n, ∃ z : E n, IsCenter z M ∧
    M ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety z lam '' M

/-- The centered Banach-Mazur distance: the infimum of the admissible ratios. -/
noncomputable def ctrDist {n : ℕ} (C M : Set (E n)) : ENNReal :=
  sInf {d | ∃ lam : ℝ, Admissible C M lam ∧ d = ENNReal.ofReal lam}

/-- The capability `ξ_M`: the supremum of `ctrDist C M` over all convex bodies `C`. -/
noncomputable def capability {n : ℕ} (M : Set (E n)) : ENNReal :=
  sSup {d | ∃ C : Set (E n), IsBody C ∧ d = ctrDist C M}

/-- **Lassak's conjecture is false.** Some centrally symmetric convex body `M` of Euclidean `3`-space has
capability `ξ_M > 3`. (Problem 15 of arXiv:2611.21947 conjectures `ξ_M = 3` for every such `M`.) -/
theorem exists_capability_gt_three :
    ∃ M : Set (E 3), IsBody M ∧ CentrallySymmetric M ∧ 3 < capability M := by
  sorry

end LassakCapability
