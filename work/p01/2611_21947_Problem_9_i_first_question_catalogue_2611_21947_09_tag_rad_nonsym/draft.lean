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

variable {n : ℕ}

/-! ### The relation "distance at most `r`" for sets -/

/-- `K ⊆ a(L) ⊆ t + r K` for some affine bijection `a` and some translation vector `t`. -/
def Rel (K L : Set (E n)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (t : E n),
    K ⊆ a '' L ∧ a '' L ⊆ (fun p => t + r • p) '' K

/-- The map `p ↦ t + r p` as an affine bijection. -/
noncomputable def scal (t : E n) (r : ℝ) (hr : r ≠ 0) : E n ≃ᵃ[ℝ] E n :=
  (LinearEquiv.smulOfNeZero ℝ (E n) r hr).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E n) t)

lemma scal_apply (t : E n) (r : ℝ) (hr : r ≠ 0) (p : E n) : scal t r hr p = t + r • p := by
  simp [scal]

lemma affine_smul (a : E n →ᵃ[ℝ] E n) (t p : E n) (r : ℝ) :
    a (t + r • p) = (a t - r • a 0) + r • a p := by
  have h1 := a.map_vadd (0 : E n) (t + r • p)
  have h2 := a.map_vadd (0 : E n) t
  have h3 := a.map_vadd (0 : E n) p
  simp only [vadd_eq_add, add_zero, map_add, map_smul] at h1 h2 h3
  rw [h1, h2, h3]; module

lemma Rel.trans {K L M : Set (E n)} {r s : ℝ} (h1 : Rel K L r) (h2 : Rel L M s) :
    Rel K M (r * s) := by
  obtain ⟨hr, a, t, h1a, h1b⟩ := h1
  obtain ⟨hs, b, u, h2a, h2b⟩ := h2
  refine ⟨mul_pos hr hs, b.trans a, a u - s • a 0 + s • t, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := h1a hx
    obtain ⟨z, hz, rfl⟩ := h2a hy
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := h2b ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h1b ⟨y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    have := affine_smul (a : E n →ᵃ[ℝ] E n) u y s
    simp only [AffineEquiv.coe_toAffineMap] at this
    simp only [AffineEquiv.trans_apply] at *
    rw [← hyz]
    change _ = a (u + s • y)
    rw [this, ← hxy]
    simp only
    module

lemma Rel.symm {K L : Set (E n)} {r : ℝ} (h : Rel K L r) : Rel L K r := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  refine ⟨hr, (scal t r hr.ne').trans a.symm, a.symm t - r • a.symm 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h2 ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp only [AffineEquiv.trans_apply, scal_apply]
    simp only at hxy
    rw [hxy]; simp
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h1 hx
    refine ⟨y, hy, ?_⟩
    have := affine_smul (a.symm : E n →ᵃ[ℝ] E n) t (a y) r
    simp only [AffineEquiv.coe_toAffineMap] at this
    simp only [AffineEquiv.trans_apply, scal_apply]
    rw [this]; simp

lemma Rel.mono {K L : Set (E n)} (hK : Convex ℝ K) (hne : K.Nonempty) {r s : ℝ}
    (h : Rel K L r) (hrs : r ≤ s) : Rel K L s := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  obtain ⟨k, hk⟩ := hne
  have hs : 0 < s := hr.trans_le hrs
  refine ⟨hs, a, t - (s - r) • k, h1, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨(r / s) • y + ((s - r) / s) • k, hK hy hk (by positivity)
    (div_nonneg (by linarith) hs.le) (by field_simp; ring), ?_⟩
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  module

/-- Images under affine bijections are at distance one. -/
lemma Rel.image (L : Set (E n)) (a : E n ≃ᵃ[ℝ] E n) : Rel (a '' L) L 1 :=
  ⟨one_pos, a, 0, subset_rfl, fun x hx => ⟨x, hx, by simp⟩⟩

lemma dBM_le {K L : Body n} {r : ℝ} (hr : 1 < r) (h : Rel L.carrier K.carrier r) :
    dBM K L ≤ ENNReal.ofReal r := by
  obtain ⟨h0, a, t, h1, h2⟩ := h
  refine iInf_le_of_le a (iInf_le_of_le ((1 - r)⁻¹ • t) (iInf_le_of_le r
    (iInf_le_of_le h0 (iInf_le_of_le ⟨h1, ?_⟩ le_rfl))))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨y, hy, ?_⟩
  have h3 : (1 - r) ≠ 0 := by linarith
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  have : t = (1 - r) • ((1 - r)⁻¹ • t) := by rw [smul_smul, mul_inv_cancel₀ h3, one_smul]
  conv_rhs => rw [this]
  module

/-! ### Separation -/

/-- Separation by a unit vector. -/
lemma exists_unit_sep {D : Set (E n)} (hc : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty)
    {y : E n} (hy : y ∉ D) : ∃ x : E n, ‖x‖ = 1 ∧ ∀ p ∈ D, ⟪x, p⟫ < ⟪x, y⟫ := by
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point hc hcl hy
  obtain ⟨p0, hp0⟩ := hne
  set w := (InnerProductSpace.toDual ℝ (E n)).symm f with hw
  have hf : ∀ z, f z = ⟪w, z⟫ := fun z => by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  have hw0 : w ≠ 0 := by
    intro h
    have := (h1 p0 hp0).trans h2
    rw [hf, hf, h] at this; simp at this
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw0], fun p hp => ?_⟩
  have := (h1 p hp).trans h2
  rw [hf, hf] at this
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_lt_mul_of_pos_left this (by positivity)

lemma subset_of_support {K D : Set (E n)} (hc : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty)
    (h : ∀ x : E n, ‖x‖ = 1 → ∀ y ∈ K, ∃ p ∈ D, ⟪x, y⟫ ≤ ⟪x, p⟫) : K ⊆ D := by
  intro y hy
  by_contra hyD
  obtain ⟨x, hx, h2⟩ := exists_unit_sep hc hcl hne hyD
  obtain ⟨p, hp, h3⟩ := h x hx y hy
  exact absurd (h2 p hp) (not_lt.mpr h3)

end Swarm
