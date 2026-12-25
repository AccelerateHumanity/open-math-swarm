import Mathlib

open Set Metric Topology Filter

namespace Swarm

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body of `E n`: a compact convex set with nonempty interior. -/
structure Body (n : ℕ) where
  /-- the underlying set of points -/
  carrier : Set (E n)
  convex : Convex ℝ carrier
  isCompact : IsCompact carrier
  interior_nonempty : (interior carrier).Nonempty

/-- The Banach-Mazur distance (Definition 1 of the source):
`d_BM(C, D) = inf {l : D ⊆ a(C) ⊆ h_l(D)}`, where `a` runs over the (invertible) affine
transformations of `E n` and `h_l` over the homotheties with an arbitrary centre `c` and ratio
`l > 0`.  The value is taken in `[0, ∞]`, so that no junk values can occur. -/
noncomputable def dBM {n : ℕ} (C D : Body n) : ENNReal :=
  ⨅ (a : E n ≃ᵃ[ℝ] E n) (c : E n) (l : ℝ) (_ : 0 < l)
    (_ : D.carrier ⊆ a '' C.carrier ∧
      a '' C.carrier ⊆ (AffineMap.homothety c l : E n →ᵃ[ℝ] E n) '' D.carrier),
    ENNReal.ofReal l

/-- `T` is an `n`-dimensional simplex: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (T : Body n) : Prop :=
  ∃ v : Fin (n + 1) → E n, AffineIndependent ℝ v ∧ T.carrier = convexHull ℝ (Set.range v)

/-- M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, Problem 12, second part: "improve the estimate (24) for bodies
`C ∈ C^n` for general `n`", where (24) is `d_BM(C, T) ≤ n + 2` for every convex body `C` and the
simplex `T` in dimension `n ≥ 2`.  The statement: in every dimension `n ≥ 2` the constant `n + 2`
can be replaced by a constant `c < n + 2` (depending only on `n`; no value of `c` is given).
The first part of Problem 12, about the constant `13/3` for `n = 3`, is not addressed. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, c < n + 2 ∧
    ∀ C T : Body n, IsSimplex T → dBM C T ≤ ENNReal.ofReal c

/-! Sanity checks of the definitions (reviewer; not part of the proof). -/
open MeasureTheory

/-- Self distance is at most one, so the infimum is not the empty one. -/
theorem dBM_self_le {n : ℕ} (C : Body n) : dBM C C ≤ 1 := by
  have h : C.carrier ⊆ (AffineEquiv.refl ℝ (E n)) '' C.carrier ∧
      (AffineEquiv.refl ℝ (E n)) '' C.carrier ⊆
        (AffineMap.homothety (0 : E n) (1 : ℝ) : E n →ᵃ[ℝ] E n) '' C.carrier := by
    constructor
    · intro x hx; exact ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
  have h2 : dBM C C ≤ ENNReal.ofReal 1 :=
    iInf_le_of_le (AffineEquiv.refl ℝ (E n)) <| iInf_le_of_le (0 : E n) <|
      iInf_le_of_le (1 : ℝ) <| iInf_le_of_le one_pos <| iInf_le_of_le h le_rfl
  simpa using h2

/-- The value is never below one (n ≥ 1). -/
theorem one_le_dBM {n : ℕ} (hn : 1 ≤ n) (C D : Body n) : 1 ≤ dBM C D := by
  refine le_iInf fun a => le_iInf fun c => le_iInf fun l => le_iInf fun hl => le_iInf fun h => ?_
  rw [ENNReal.one_le_ofReal]
  by_contra hlt
  push Not at hlt
  have h1 := measure_mono (μ := (volume : Measure (E n))) (h.1.trans h.2)
  rw [Measure.addHaar_image_homothety] at h1
  have h0 : (volume : Measure (E n)) D.carrier ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ D.interior_nonempty).ne'
  have ht : (volume : Measure (E n)) D.carrier ≠ ⊤ := D.isCompact.measure_ne_top
  have h2 : ENNReal.ofReal |l ^ Module.finrank ℝ (E n)| < 1 := by
    rw [ENNReal.ofReal_lt_one, abs_of_pos (by positivity)]
    exact pow_lt_one₀ hl.le hlt (by simp; omega)
  have h3 := ENNReal.mul_lt_mul_left h0 ht h2
  simp only [one_mul] at h3
  exact absurd h1 (not_le.2 h3)

/-- Degenerate affine maps cannot satisfy `D ⊆ a(C)`; only bijections matter. -/
theorem bij_of_subset {n : ℕ} (C D : Body n) (a : E n →ᵃ[ℝ] E n) (h : D.carrier ⊆ a '' C.carrier) :
    Function.Bijective a := by
  have hs : Function.Surjective a := by
    have h1 : affineSpan ℝ (Set.range a) = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← isOpen_interior.affineSpan_eq_top D.interior_nonempty]
      exact affineSpan_mono ℝ (interior_subset.trans (h.trans (Set.image_subset_range _ _)))
    rw [← Set.image_univ] at h1
    have h2 := AffineSubspace.map_span a (Set.univ : Set (E n))
    rw [h1, AffineSubspace.span_univ] at h2
    intro y
    have : y ∈ (⊤ : AffineSubspace ℝ (E n)).map a := by rw [h2]; trivial
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩
  have hl : Function.Surjective a.linear := a.linear_surjective_iff.2 hs
  exact ⟨a.linear_injective_iff.1 (LinearMap.injective_iff_surjective.2 hl), hs⟩

/-- Simplices exist as bodies in every dimension, so the statement is not vacuous. -/
theorem exists_simplex (n : ℕ) : ∃ T : Body n, IsSimplex T := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (n + 1)) ℝ (E n)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  exact ⟨⟨convexHull ℝ (Set.range b), convex_convexHull _ _, (Set.finite_range b).isCompact_convexHull ℝ,
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 b.tot⟩, b, b.ind, rfl⟩

#print axioms one_le_dBM
#print axioms bij_of_subset
#print axioms exists_simplex
#print axioms dBM_self_le
end Swarm
