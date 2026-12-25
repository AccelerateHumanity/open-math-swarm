import Mathlib

open Set Metric Topology Filter
open scoped RealInnerProductSpace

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

/-- The radius of the class of all convex bodies of `E n` for the Banach-Mazur distance:
the infimum over all centres `K` of the supremum over all `L` of `d_BM(K, L)`.  (The distance is
invariant under affine equivalence, so using bodies instead of their affine classes changes
nothing.) -/
noncomputable def radius (n : ℕ) : ENNReal := ⨅ K : Body n, ⨆ L : Body n, dBM K L

/-- M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, Problem 9 (i), first question, answered affirmatively: for every
`n ≥ 3` the radius of the class of `n`-dimensional convex bodies is strictly smaller than `n`. -/
def Statement : Prop := ∀ n : ℕ, 3 ≤ n → radius n < (n : ENNReal)


/-- Meaning check: the ENNReal statement is equivalent to a version with real numbers only. -/
theorem statement_iff : Statement ↔ ∀ n : ℕ, 3 ≤ n → ∃ K : Body n, ∃ r : ℝ, r < n ∧
    ∀ L : Body n, ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n) (l : ℝ), 0 < l ∧ l ≤ r ∧
      L.carrier ⊆ a '' K.carrier ∧
      a '' K.carrier ⊆ (fun p => c + l • (p - c)) '' L.carrier := by
  have hh : ∀ {n : ℕ} (c : E n) (l : ℝ),
      ((AffineMap.homothety c l : E n →ᵃ[ℝ] E n) : E n → E n) = fun p => c + l • (p - c) := by
    intro n c l; ext1 p
    simp [AffineMap.homothety_apply, add_comm]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  constructor
  · intro h
    obtain ⟨K, hK⟩ := iInf_lt_iff.mp h
    obtain ⟨q, hq1, hq2⟩ := exists_between hK
    have hqt : q ≠ ⊤ := (hq2.trans (ENNReal.natCast_lt_top n)).ne
    refine ⟨K, q.toReal, ?_, fun L => ?_⟩
    · simpa using (ENNReal.toReal_lt_toReal hqt (ENNReal.natCast_ne_top n)).mpr hq2
    · have h1 : dBM K L < q := (le_iSup (fun L => dBM K L) L).trans_lt hq1
      simp only [dBM, iInf_lt_iff] at h1
      obtain ⟨a, c, l, hl, hs, hlt⟩ := h1
      rw [hh] at hs
      exact ⟨a, c, l, hl, (ENNReal.ofReal_le_iff_le_toReal hqt).mp hlt.le, hs.1, hs.2⟩
  · rintro ⟨K, r, hr, h⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    refine (iInf_le _ K).trans_lt (lt_of_le_of_lt (iSup_le fun L => ?_)
      (b := ENNReal.ofReal r) ?_)
    · obtain ⟨a, c, l, hl, hlr, h1, h2⟩ := h L
      rw [← hh] at h2
      exact (iInf_le_of_le a <| iInf_le_of_le c <| iInf_le_of_le l <| iInf_le_of_le hl <|
        iInf_le_of_le ⟨h1, h2⟩ le_rfl).trans (ENNReal.ofReal_le_ofReal hlr)
    · rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff hn0).mpr hr

/-- Any affine map (not assumed invertible) whose image of a body contains a body is bijective. -/
theorem affine_bij {n : ℕ} (C D : Body n) (a : E n →ᵃ[ℝ] E n)
    (h : D.carrier ⊆ a '' C.carrier) : Function.Bijective a := by
  have h1 : affineSpan ℝ (Set.range a) = ⊤ := by
    have h2 := D.interior_nonempty.mono (subset_rfl : interior D.carrier ⊆ _)
    have h3 : affineSpan ℝ (interior D.carrier) = ⊤ :=
      isOpen_interior.affineSpan_eq_top h2
    exact top_le_iff.mp (h3 ▸ affineSpan_mono ℝ
      (interior_subset.trans (h.trans (Set.image_subset_range _ _))))
  have hs : Function.Surjective a := by
    have h4 : (Set.range a) = (((⊤ : AffineSubspace ℝ (E n)).map a : AffineSubspace ℝ (E n)) : Set (E n)) := by
      simp
    rw [h4, AffineSubspace.affineSpan_coe] at h1
    intro y
    have : y ∈ (((⊤ : AffineSubspace ℝ (E n)).map a : AffineSubspace ℝ (E n)) : Set (E n)) := by
      rw [h1]; trivial
    rwa [← h4] at this
  have hl := a.linear_surjective_iff.mpr hs
  exact ⟨a.linear_injective_iff.mp (LinearMap.injective_iff_surjective.mpr hl), hs⟩

end Swarm
#print axioms Swarm.statement_iff
#print axioms Swarm.affine_bij
