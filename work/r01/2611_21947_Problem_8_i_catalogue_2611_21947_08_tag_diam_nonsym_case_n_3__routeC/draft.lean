import Mathlib

/-! DRAFT: the theorem `core` below is not proved in Lean (it contains `sorry`).
A pen-and-paper proof is in writeup.md, Sections 1 to 3. Everything else compiles. -/

namespace Swarm

open scoped RealInnerProductSpace
open Finset

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The ratios `lam > 0` for which there are an affine map `a` and a homothety `h` with ratio `lam` such that
`D ⊆ a(C) ⊆ h(D)`. -/
def ratios {n : ℕ} (C D : Set (E n)) : Set ℝ :=
  {lam | 0 < lam ∧ ∃ (a : E n →ᵃ[ℝ] E n) (c : E n),
    D ⊆ a '' C ∧ a '' C ⊆ (AffineMap.homothety c lam) '' D}

/-- The Banach-Mazur distance of Definition 1 of arXiv:2611.21947. -/
noncomputable def dBM {n : ℕ} (C D : Set (E n)) : ℝ := sInf (ratios C D)

/-- Problem 8(i) of arXiv:2611.21947, answered positively: for every `n ≥ 3` there are convex bodies `K, L` in `ℝⁿ`
(compact, convex, with non-empty interior) with Banach-Mazur distance larger than `n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ K L : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty ∧ (interior (L : Set (E n))).Nonempty ∧
      (n : ℝ) < dBM (K : Set (E n)) (L : Set (E n))

/-- Data of a simplex with vertices `x i` in `K`, barycentric coordinates `l i`, and lower bounds `c i` of `l i` on `K`. -/
structure Inscribed {n : ℕ} (K : Set (E n)) where
  x : Fin (n + 1) → E n
  l : Fin (n + 1) → (E n →ᵃ[ℝ] ℝ)
  c : Fin (n + 1) → ℝ
  mem : ∀ i, x i ∈ K
  dual : ∀ i j, l i (x j) = if i = j then 1 else 0
  sum_l : ∀ y, ∑ i, l i y = 1
  le : ∀ i, ∀ y ∈ K, c i ≤ l i y

/-- Lemma 1 of the write-up: a ratio for `(K, simplex)` gives an inscribed simplex with `1 - ∑ c i = lam`. -/
lemma exists_inscribed {n : ℕ} (K : Set (E n)) (b : AffineBasis (Fin (n + 1)) ℝ (E n)) {lam : ℝ}
    (h : lam ∈ ratios K (convexHull ℝ (Set.range b))) : ∃ S : Inscribed K, 1 - ∑ i, S.c i = lam := by
  obtain ⟨hpos, a, p, h1, h2⟩ := h
  have hv : ∀ i, ∃ x ∈ K, a x = b i := fun i => h1 (subset_convexHull ℝ _ ⟨i, rfl⟩)
  choose x hxK hx using hv
  refine ⟨⟨x, fun i => (b.coord i).comp a, fun i => (1 - lam) * b.coord i p, hxK, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp [hx, AffineBasis.coord_apply]
  · intro y
    simp
  · intro i y hy
    obtain ⟨z, hz, hzy⟩ := h2 ⟨y, hy, rfl⟩
    have hz0 : 0 ≤ b.coord i z := by
      rw [AffineBasis.convexHull_eq_nonneg_coord] at hz
      exact hz i
    have : b.coord i (a y) = lam * b.coord i z + (1 - lam) * b.coord i p := by
      rw [← hzy, AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      ring
    simp only [AffineMap.comp_apply, this]
    nlinarith [mul_nonneg hpos.le hz0]
  · simp only [← Finset.mul_sum, b.sum_coord_apply_eq_one]
    ring

/-- Identity (0.2): `∑ ⟨ν i, x i⟩ = n`, written without coordinates. -/
lemma sum_linear {n : ℕ} {K : Set (E n)} (S : Inscribed K) :
    ∑ i, (S.l i (S.x i) - S.l i 0) = n := by
  rw [Finset.sum_sub_distrib, S.sum_l]
  simp [S.dual]

/-- Step 3 of the write-up: the limit inequality (3.2) forces `0 ≤ ⟨N β, β⟩`. -/
lemma second_order {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N H : V →ₗ[ℝ] V)
    (hN : N.IsSymmetric) (hH : H.IsSymmetric) (β t : V)
    (h : ∀ w : V, ⟪w, t - H (N t) - (β - H (N β))⟫ - (1 / 2) * ⟪w, H w⟫
      - 2 * ⟪β - H (N β), N t⟫ ≤ 0) : 0 ≤ ⟪N β, β⟫ := by
  have h1 := h ((2 : ℝ) • N β)
  have e1 : ⟪N β, t⟫ = ⟪β, N t⟫ := hN β t
  have e2 : ⟪N β, H (N t)⟫ = ⟪H (N β), N t⟫ := (hH (N β) (N t)).symm
  simp only [map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at h1
  rw [e1, e2] at h1
  linarith

/-- The analytic core (write-up, Sections 1 to 3). NOT PROVED IN LEAN. -/
theorem core (n : ℕ) (hn : 3 ≤ n) : ∃ K : ConvexBody (E n), (interior (K : Set (E n))).Nonempty ∧
    ∃ μ : ℝ, (n : ℝ) < μ ∧ ∀ S : Inscribed (K : Set (E n)), μ ≤ 1 - ∑ i, S.c i := by
  sorry

/-- For a body with interior and a simplex some ratio exists (needed because `sInf ∅ = 0`). -/
lemma ratios_nonempty {n : ℕ} (K L : ConvexBody (E n)) (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) : (ratios (K : Set (E n)) (L : Set (E n))).Nonempty := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨q, hq⟩ := hL
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  obtain ⟨s, hs, hsL⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  obtain ⟨A, hA⟩ := K.isCompact.isBounded.subset_closedBall p
  obtain ⟨B, hB⟩ := L.isCompact.isBounded.subset_closedBall q
  have hA0 : 0 ≤ A := by
    have := hA (interior_subset hp)
    simpa using this
  have hB0 : 0 ≤ B := by
    have := hB (interior_subset hq)
    simpa using this
  set k : ℝ := (B + 1) / r with hk
  have hk0 : 0 < k := by positivity
  set lam : ℝ := (k * A + 1) / s with hlam
  have hl0 : 0 < lam := by positivity
  refine ⟨lam, hl0, (AffineMap.homothety q k).comp (AffineEquiv.constVAdd ℝ (E n) (q - p)).toAffineMap, q, ?_, ?_⟩
  · intro y hy
    refine ⟨p + k⁻¹ • (y - q), interior_subset (hrK ?_), ?_⟩
    · have h1 : ‖y - q‖ ≤ B := by simpa [dist_eq_norm] using hB hy
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hk0, hk, div_mul_cancel₀ _ hr.ne']
      linarith
    · simp only [AffineMap.comp_apply, AffineMap.homothety_apply, AffineEquiv.coe_toAffineMap,
        AffineEquiv.constVAdd_apply, vadd_eq_add, vsub_eq_sub]
      have : q - p + (p + k⁻¹ • (y - q)) - q = k⁻¹ • (y - q) := by abel
      rw [this, smul_inv_smul₀ hk0.ne', sub_add_cancel]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨q + lam⁻¹ • (k • (y - p)), interior_subset (hsL ?_), ?_⟩
    · have h1 : ‖y - p‖ ≤ A := by simpa [dist_eq_norm] using hA hy
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hk0.le, inv_mul_lt_iff₀ hl0, hlam,
        div_mul_cancel₀ _ hs.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 hk0.le]
    · simp only [AffineMap.comp_apply, AffineMap.homothety_apply, AffineEquiv.coe_toAffineMap,
        AffineEquiv.constVAdd_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
      rw [smul_inv_smul₀ hl0.ne']
      congr 2
      abel

theorem solution : Statement := by
  intro n hn
  obtain ⟨K, hK, μ, hμ, hcore⟩ := core n hn
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (n + 1)) ℝ (E n)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  let L : ConvexBody (E n) := ⟨convexHull ℝ (Set.range b), convex_convexHull ℝ _,
    (Set.finite_range b).isCompact_convexHull ℝ, (Set.range_nonempty b).convexHull⟩
  have hL : (interior (L : Set (E n))).Nonempty :=
    ⟨_, b.centroid_mem_interior_convexHull⟩
  refine ⟨K, L, hK, hL, lt_of_lt_of_le hμ (le_csInf (ratios_nonempty K L hK hL) ?_)⟩
  intro lam hlam
  obtain ⟨S, hS⟩ := exists_inscribed (K : Set (E n)) b hlam
  exact hS ▸ hcore S

end Swarm
