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
    change _ = a (b z)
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
lemma compact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have : convexHull ℝ s = ⋃ k ∈ Finset.range (Module.finrank ℝ V + 2),
      (fun z : (Fin k → ℝ) × (Fin k → V) => ∑ i, z.1 i • z.2 i) ''
        (stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi fun _ => s) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc := hai.card_le_finrank_succ
      have hc2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ V :=
        Submodule.finrank_le _
      let e := Fintype.equivFin ι
      simp only [mem_iUnion]
      refine ⟨Fintype.card ι, by simp; omega, (w ∘ e.symm, z ∘ e.symm),
        ⟨⟨fun i => (hw _).le, ?_⟩, fun i _ => hz ⟨_, rfl⟩⟩, ?_⟩
      · rw [← hw1]; exact Equiv.sum_comp e.symm w
      · rw [← hx]; exact Equiv.sum_comp e.symm fun i => w i • z i
    · simp only [iUnion_subset_iff]
      rintro k _ _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (mem_univ i))
  rw [this]
  refine Finset.isCompact_biUnion _ fun k _ => ?_
  exact ((isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)

/-! ### Separation from a flag -/

lemma sep {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : Submodule ℝ W) (h : W →L[ℝ] ℝ) (hL : ∀ x ∈ L, h x = 0) {U : Set W} (hU : IsCompact U)
    (hne : U.Nonempty) (hpos : ∀ u ∈ U, 0 < h u) :
    ∃ u ∈ U, ∀ U' ⊆ U, IsCompact U' → (∀ y ∈ U', y ∉ L ⊔ Submodule.span ℝ {u}) →
      ∃ g : W →L[ℝ] ℝ, (∀ x ∈ L ⊔ Submodule.span ℝ {u}, g x = 0) ∧ ∀ y ∈ U', 0 < g y := by
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  have hq' : ∀ x ∈ L, (q x : W) = x := fun x hx => by
    have := LinearMap.congr_fun hq ⟨x, hx⟩
    exact congrArg Subtype.val this
  let π : W →ₗ[ℝ] W := LinearMap.id - L.subtype ∘ₗ q
  have hπ : ∀ x, π x = x - (q x : W) := fun x => rfl
  have hπL : ∀ x ∈ L, π x = 0 := fun x hx => by rw [hπ, hq' x hx, sub_self]
  have hhπ : ∀ x, h (π x) = h x := fun x => by
    rw [hπ, map_sub, hL _ (q x).2, sub_zero]
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  let f : W → W := fun u => (h u)⁻¹ • π u
  have hK0 : IsCompact (f '' U) := hU.image_of_continuousOn
    ((h.continuous.continuousOn.inv₀ fun u hu => (hpos u hu).ne').smul hπc.continuousOn)
  have hK : IsCompact (convexHull ℝ (f '' U)) := compact_hull hK0
  obtain ⟨e, he⟩ := hK.extremePoints_nonempty ((hne.image f).convexHull)
  obtain ⟨u, hu, hue⟩ := extremePoints_convexHull_subset he
  have hconv := ((convex_convexHull ℝ (f '' U)).mem_extremePoints_iff_convex_sdiff.1 he).2
  have hu0 := hpos u hu
  refine ⟨u, hu, fun U' hU'U hU'c hU' => ?_⟩
  let Z : Set W := {z | 0 < h z ∧ (h z)⁻¹ • z ∈ convexHull ℝ (f '' U) \ {e}}
  have hZ : Convex ℝ Z := by
    refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => ?_
    have hs : 0 < h (a • x + b • y) := by
      rw [map_add, map_smul, map_smul]
      exact add_pos (mul_pos ha hx.1) (mul_pos hb hy.1)
    refine ⟨hs, ?_⟩
    have h1 := hx.1
    have h2 := hy.1
    have := hconv hx.2 hy.2 (a := a * h x / h (a • x + b • y)) (b := b * h y / h (a • x + b • y))
      (by positivity) (by positivity) (by
        rw [← add_div, div_eq_one_iff_eq hs.ne']; simp)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> field_simp
  have hsub : convexHull ℝ U' ⊆ π ⁻¹' Z := by
    refine convexHull_min (fun y hy => ?_) (hZ.linear_preimage π)
    have hy0 := hpos y (hU'U hy)
    refine ⟨by rw [hhπ]; exact hy0, ?_, ?_⟩
    · rw [hhπ]; exact subset_convexHull ℝ _ ⟨y, hU'U hy, rfl⟩
    · intro hye
      rw [mem_singleton_iff, hhπ, ← hue] at hye
      apply hU' y hy
      have h3 : π y = (h y * (h u)⁻¹) • π u := by
        rw [mul_smul]
        change _ = h y • f u
        rw [← hye, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
      have h4 : y = ((q y : W) - (h y * (h u)⁻¹) • (q u : W)) + (h y * (h u)⁻¹) • u := by
        rw [hπ, hπ] at h3
        have : y = (h y * (h u)⁻¹) • (u - (q u : W)) + (q y : W) := by rw [← h3]; abel
        conv_lhs => rw [this]
        module
      rw [h4]
      exact Submodule.add_mem_sup (L.sub_mem (q y).2 (L.smul_mem _ (q u).2))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
  have hdis : Disjoint (convexHull ℝ U') (L ⊔ Submodule.span ℝ {u} : Submodule ℝ W) := by
    rw [Set.disjoint_left]
    intro x hx hxL
    have hxZ := hsub hx
    obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.1 hxL
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    have h5 : π (l + c • u) = c • π u := by rw [map_add, hπL l hl, zero_add, map_smul]
    have h6 : h (π (l + c • u)) = c * h u := by
      rw [h5, map_smul, hhπ, smul_eq_mul]
    obtain ⟨h7, -, h8⟩ := hxZ
    rw [h6] at h7 h8
    apply h8
    have hc : 0 < c := pos_of_mul_pos_left h7 hu0.le
    rw [h5, mem_singleton_iff, ← hue, smul_smul]
    change _ = (h u)⁻¹ • π u
    congr 1
    field_simp
  obtain ⟨g, s, t, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ U')
    (compact_hull hU'c) (Submodule.convex _) (Submodule.isClosed_of_finiteDimensional _) hdis
  have hg0 : ∀ x ∈ L ⊔ Submodule.span ℝ {u}, g x = 0 := by
    intro x hx
    by_contra hne
    have := h3 ((t / g x) • x) (Submodule.smul_mem _ _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    exact lt_irrefl _ this
  have ht0 : t < 0 := by simpa using h3 0 (Submodule.zero_mem _)
  refine ⟨-g, fun x hx => by simp [hg0 x hx], fun y hy => ?_⟩
  have := h1 y (subset_convexHull ℝ _ hy)
  simp only [neg_apply]
  linarith

/-! ### Families of maximal determinant -/

/-- Determinant of a family of `N` vectors (as rows). -/
noncomputable def dt {N : ℕ} (v : Fin N → Fin N → ℝ) : ℝ := (Matrix.of v).det

lemma dt_cont {N : ℕ} : Continuous (dt (N := N)) :=
  Continuous.matrix_det (continuous_id)

lemma cramer {N : ℕ} (v : Fin N → Fin N → ℝ) (y : Fin N → ℝ) :
    ∑ i, dt (Function.update v i y) • v i = dt v • y := by
  have h := Matrix.mulVec_cramer (Matrix.of v).transpose y
  rw [Matrix.det_transpose] at h
  rw [dt, ← h]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cramer_transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

lemma dt_indep {N : ℕ} {v : Fin N → Fin N → ℝ} : dt v ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [dt, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of v)).symm

/-- `w` is a family in `V` whose determinant has absolute value `M`. -/
def Mx {N : ℕ} (V : Set (Fin N → ℝ)) (M : ℝ) (w : Fin N → Fin N → ℝ) : Prop :=
  (∀ i, w i ∈ V) ∧ |dt w| = M

lemma Mx_compact {N : ℕ} {V : Set (Fin N → ℝ)} (hV : IsCompact V) (M : ℝ)
    (v : Fin N → Fin N → ℝ) (I : Finset (Fin N)) :
    IsCompact {y | ∃ w, (Mx V M w ∧ ∀ i ∈ I, w i = v i) ∧ ∃ l ∉ I, w l = y} := by
  have h1 : IsCompact {w | Mx V M w ∧ ∀ i ∈ I, w i = v i} := by
    have h2 : IsCompact (Set.univ.pi fun _ : Fin N => V) := isCompact_univ_pi fun _ => hV
    have h3 : IsClosed {w : Fin N → Fin N → ℝ | |dt w| = M} :=
      isClosed_eq dt_cont.abs continuous_const
    have h4 : IsClosed {w : Fin N → Fin N → ℝ | ∀ i ∈ I, w i = v i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    convert (h2.inter_right h3).inter_right h4 using 1
    ext w
    simp [Mx]
  have h5 : {y | ∃ w, (Mx V M w ∧ ∀ i ∈ I, w i = v i) ∧ ∃ l ∉ I, w l = y} =
      ⋃ l ∈ Finset.univ \ I, (fun w : Fin N → Fin N → ℝ => w l) ''
        {w | Mx V M w ∧ ∀ i ∈ I, w i = v i} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨w, hw, l, hl, rfl⟩; exact ⟨l, hl, w, hw, rfl⟩
    · rintro ⟨l, hl, w, hw, rfl⟩; exact ⟨w, hw, l, hl, rfl⟩
  rw [h5]
  exact Finset.isCompact_biUnion _ fun l _ => h1.image (continuous_apply l)

/-- The flag construction. -/
lemma flag {N : ℕ} {V : Set (Fin N → ℝ)} (hV : IsCompact V) {M : ℝ} (hM : 0 < M)
    (h0 : (Fin N → ℝ) →L[ℝ] ℝ) (hh0 : ∀ y ∈ V, 0 < h0 y) (hne : ∃ v, Mx V M v) :
    ∀ k ≤ N, ∃ v, Mx V M v ∧ ∃ I : Finset (Fin N), I.card = k ∧
      ∃ h : (Fin N → ℝ) →L[ℝ] ℝ, (∀ i ∈ I, h (v i) = 0) ∧
        ∀ w, Mx V M w → (∀ i ∈ I, w i = v i) → ∀ j ∉ I, 0 < h (w j) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, ∅, rfl, h0, by simp, fun w hw _ j _ => hh0 _ (hw.1 j)⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hv, I, hI, h, hh, hw⟩ := ih (by omega)
    obtain ⟨j0, hj0⟩ : ∃ j, j ∉ I := by
      by_contra hcon
      push Not at hcon
      have : I = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
      rw [this, Finset.card_univ, Fintype.card_fin] at hI
      omega
    have hLz : ∀ x ∈ Submodule.span ℝ (v '' (I : Set (Fin N))), h x = 0 := by
      intro x hx
      have : Submodule.span ℝ (v '' (I : Set (Fin N))) ≤ LinearMap.ker (h : (Fin N → ℝ) →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hh i hi
      exact this hx
    obtain ⟨u, ⟨w, ⟨hwM, hwv⟩, j, hj, rfl⟩, hu⟩ :=
      sep (Submodule.span ℝ (v '' (I : Set (Fin N)))) h hLz (Mx_compact hV M v I)
        ⟨v j0, v, ⟨hv, fun _ _ => rfl⟩, j0, hj0, rfl⟩
        (by rintro _ ⟨w, hw1, l, hl, rfl⟩; exact hw w hw1.1 hw1.2 l hl)
    have key := hu {y | ∃ w', (Mx V M w' ∧ ∀ i ∈ insert j I, w' i = w i) ∧
      ∃ l ∉ insert j I, w' l = y} ?_ (Mx_compact hV M w (insert j I)) ?_
    · obtain ⟨g, hg1, hg2⟩ := key
      refine ⟨w, hwM, insert j I, by rw [Finset.card_insert_of_notMem hj, hI], g, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hg1 _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        · exact hg1 _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, (hwv i hi).symm⟩))
      · intro w' h1 h2 l hl
        exact hg2 _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩
    · rintro _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩
      refine ⟨w', ⟨h1, fun i hi => ?_⟩, l, fun hl' => hl (Finset.mem_insert_of_mem hl'), rfl⟩
      rw [h2 i (Finset.mem_insert_of_mem hi), hwv i hi]
    · rintro _ ⟨w', ⟨h1, h2⟩, l, hl, rfl⟩ hmem
      have hli : LinearIndependent ℝ w' := dt_indep.1 (abs_pos.1 (by rw [h1.2]; exact hM))
      refine hli.notMem_span_image (s := ((insert j I : Finset (Fin N)) : Set (Fin N)))
        (by exact_mod_cast hl) ?_
      refine (sup_le ?_ ?_ : _ ≤ Submodule.span ℝ (w' '' _)) hmem
      · refine Submodule.span_mono ?_
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨i, by simpa using Or.inr hi, ?_⟩
        rw [h2 i (Finset.mem_insert_of_mem hi), hwv i hi]
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨j, by simp, h2 j (Finset.mem_insert_self _ _)⟩

/-- Among the families of maximal determinant there is one, `v`, with an index `j` such that the
`j`-th coordinate never takes the value `-1` on `V`. -/
lemma core {n : ℕ} {V : Set (Fin (n + 1) → ℝ)} (hV : IsCompact V)
    (h0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hh0 : ∀ y ∈ V, 0 < h0 y)
    {v0 : Fin (n + 1) → Fin (n + 1) → ℝ} (hv0 : ∀ i, v0 i ∈ V) (hd : dt v0 ≠ 0) :
    ∃ v, (∀ i, v i ∈ V) ∧ dt v ≠ 0 ∧ (∀ w, (∀ i, w i ∈ V) → |dt w| ≤ |dt v|) ∧
      ∃ j, ∀ y ∈ V, dt (Function.update v j y) ≠ -dt v := by
  have h2 : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => V) := isCompact_univ_pi fun _ => hV
  obtain ⟨m, hm, hmax⟩ := h2.exists_isMaxOn ⟨v0, fun i _ => hv0 i⟩ dt_cont.abs.continuousOn
  have hmax' : ∀ w : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i, w i ∈ V) → |dt w| ≤ |dt m| :=
    fun w hw => hmax (fun i _ => hw i)
  have hM : 0 < |dt m| := (abs_pos.2 hd).trans_le (hmax' v0 hv0)
  obtain ⟨v, hv, I, hI, h, hh, hw⟩ := flag hV hM h0 hh0 ⟨m, fun i => hm i (mem_univ i), rfl⟩ n
    (by omega)
  have hdv : dt v ≠ 0 := abs_pos.1 (by rw [hv.2]; exact hM)
  obtain ⟨j, hj⟩ : ∃ j, Iᶜ = {j} := Finset.card_eq_one.1 (by
    rw [Finset.card_compl, hI, Fintype.card_fin]; omega)
  have hjI : j ∉ I := by rw [← Finset.mem_compl, hj]; simp
  have hI' : ∀ i, i ≠ j → i ∈ I := fun i hi => by
    by_contra hcon
    rw [← Finset.mem_compl, hj] at hcon
    exact hi (by simpa using hcon)
  refine ⟨v, hv.1, hdv, by rw [hv.2]; exact hmax', j, fun y hy hcon => ?_⟩
  have h1 : Mx V |dt m| (Function.update v j y) := by
    refine ⟨fun i => ?_, by rw [hcon, abs_neg, hv.2]⟩
    by_cases hij : i = j
    · subst hij; simpa using hy
    · simpa [hij] using hv.1 i
  have h3 := hw _ h1 (fun i hi => Function.update_of_ne (by rintro rfl; exact hjI hi) _ _) j hjI
  rw [Function.update_self] at h3
  have h4 := hw v hv (fun _ _ => rfl) j hjI
  have h5 := congrArg h (cramer v y)
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [map_smul, hh i (hI' i hi), smul_zero])
    (by simp), map_smul, map_smul, hcon, smul_eq_mul, smul_eq_mul] at h5
  have : dt v * (h y + h (v j)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hdv h
  · linarith

/-! ### Simplices and barycentric coordinates -/

/-- Homogeneous coordinates `(1, x)`. -/
def lft (x : E n) : Fin (n + 1) → ℝ := Fin.cons 1 fun i => x i

lemma lft_cont : Continuous (lft (n := n)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [lft] using continuous_const
  · simp only [lft, Fin.cons_succ]; fun_prop

/-- The determinant of the lifted family. -/
noncomputable def dd (p : Fin (n + 1) → E n) : ℝ := dt fun i => lft (p i)

/-- Barycentric coordinates with respect to `p`. -/
noncomputable def bc (p : Fin (n + 1) → E n) (i : Fin (n + 1)) (x : E n) : ℝ :=
  dt (Function.update (fun i => lft (p i)) i (lft x)) / dd p

lemma bc_lft {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) :
    ∑ i, bc p i x • lft (p i) = lft x := by
  have h := congrArg (fun z => (dd p)⁻¹ • z) (cramer (fun i => lft (p i)) (lft x))
  rw [Finset.smul_sum] at h
  change _ = (dd p)⁻¹ • dd p • lft x at h
  rw [smul_smul, inv_mul_cancel₀ hp, one_smul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, bc, div_eq_inv_mul]

lemma bc_sum {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) : ∑ i, bc p i x = 1 := by
  have h := congrFun (bc_lft hp x) 0
  simpa [lft, Finset.sum_apply] using h

lemma bc_comb {p : Fin (n + 1) → E n} (hp : dd p ≠ 0) (x : E n) : ∑ i, bc p i x • p i = x := by
  ext k
  have h := congrFun (bc_lft hp x) k.succ
  simpa [lft, Finset.sum_apply] using h

lemma dd_iff {p : Fin (n + 1) → E n} : dd p ≠ 0 ↔ AffineIndependent ℝ p := by
  rw [dd, dt_indep, affineIndependent_iff, linearIndependent_iff']
  refine forall_congr' fun s => forall_congr' fun w => ?_
  have h1 : (∑ i ∈ s, w i • lft (p i) = 0) ↔ (s.sum w = 0 ∧ ∑ i ∈ s, w i • p i = 0) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrFun h 0
        simpa [lft, Finset.sum_apply] using this
      · ext k
        have := congrFun h k.succ
        simpa [lft, Finset.sum_apply] using this
    · rintro ⟨h, h'⟩
      ext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa [lft, Finset.sum_apply] using h
      · have := congrArg (fun z : E n => z k) h'
        simpa [lft, Finset.sum_apply] using this
  rw [h1, and_imp]

lemma dd_cont : Continuous (dd (n := n)) :=
  dt_cont.comp (continuous_pi fun i => lft_cont.comp (continuous_apply i))

lemma bc_num_cont (i : Fin (n + 1)) : Continuous fun q : (Fin (n + 1) → E n) × E n =>
    dt (Function.update (fun i => lft (q.1 i)) i (lft q.2)) := by
  refine dt_cont.comp ?_
  refine Continuous.update (continuous_pi fun j => ?_) i (lft_cont.comp continuous_snd)
  exact lft_cont.comp ((continuous_apply j).comp continuous_fst)

/-- `D` contains the vertices `p i` of a simplex which, blown up to the size `1 + ∑ m i ≤ c`,
covers `D`. -/
def Good (D : Set (E n)) (c : ℝ) : Prop :=
  ∃ (p : Fin (n + 1) → E n) (m : Fin (n + 1) → ℝ), (∀ i, p i ∈ D) ∧ dd p ≠ 0 ∧
    (∀ i, ∀ x ∈ D, -m i ≤ bc p i x) ∧ 0 < 1 + ∑ i, m i ∧ 1 + ∑ i, m i ≤ c

lemma Good.rel {D : Set (E n)} {c : ℝ} (h : Good D c) (hD : Convex ℝ D) :
    ∃ p : Fin (n + 1) → E n, AffineIndependent ℝ p ∧ Rel (convexHull ℝ (range p)) D c := by
  obtain ⟨p, m, hp, hd, hm, h0, hc⟩ := h
  refine ⟨p, dd_iff.1 hd, Rel.mono (convex_convexHull ℝ _) ((range_nonempty p).convexHull)
    ⟨h0, AffineEquiv.refl ℝ _, -∑ i, m i • p i, ?_, ?_⟩ hc⟩
  · intro x hx
    exact ⟨x, convexHull_min (by rintro _ ⟨i, rfl⟩; exact hp i) hD hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨∑ i, ((bc p i x + m i) / (1 + ∑ i, m i)) • p i, ?_, ?_⟩
    · refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
        fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact div_nonneg (by linarith [hm i x hx]) h0.le
      · rw [← Finset.sum_div, Finset.sum_add_distrib, bc_sum hd, div_self h0.ne']
    · simp only [AffineEquiv.refl_apply]
      conv_rhs => rw [← bc_comb hd x]
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ h0.ne']
      module

lemma core_uniform {C : Set (E n)} (hC : IsCompact C) {p0 : Fin (n + 1) → E n}
    (hp0 : ∀ i, p0 i ∈ C) (hd0 : dd p0 ≠ 0) :
    ∃ c : ℝ, c < n + 2 ∧ ∃ η > 0, ∀ D : Set (E n), (∀ x ∈ C, ∃ y ∈ D, dist x y < η) →
      (∀ y ∈ D, ∃ x ∈ C, dist y x < η) → Good D c := by
  obtain ⟨v, hvV, hdv, hmax, j, hj⟩ := core (hC.image lft_cont)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)
    (by rintro _ ⟨x, -, rfl⟩; simp [lft]) (fun i => ⟨p0 i, hp0 i, rfl⟩) hd0
  choose p hpC hpv using hvV
  obtain rfl : (fun i => lft (p i)) = v := funext hpv
  change dd p ≠ 0 at hdv
  have habs : ∀ i, ∀ x ∈ C, |bc p i x| ≤ 1 := by
    intro i x hx
    rw [bc, abs_div, div_le_one (abs_pos.2 hdv)]
    refine hmax _ fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using ⟨x, hx, rfl⟩
    · simpa [hk] using ⟨p k, hpC k, rfl⟩
  have hjx : ∀ x ∈ C, -1 < bc p j x := by
    intro x hx
    refine lt_of_le_of_ne (abs_le.1 (habs j x hx)).1 fun h => hj _ ⟨x, hx, rfl⟩ ?_
    rw [bc, eq_div_iff hdv] at h
    rw [← h]; change _ = -dd p; ring
  have hbcc : ContinuousOn (bc p j) C := by
    have : Continuous (bc p j) :=
      ((bc_num_cont j).comp (Continuous.prodMk_right p)).div_const _
    exact this.continuousOn
  obtain ⟨x0, hx0, hmin⟩ := hC.exists_isMinOn ⟨_, hp0 0⟩ hbcc
  set A : ℝ := bc p j x0 + 1 with hA
  have hA0 : 0 < A := by linarith [hjx x0 hx0]
  have hA2 : A ≤ 2 := by linarith [(abs_le.1 (habs j x0 hx0)).2]
  have hn : (0 : ℝ) < n + 1 := by positivity
  set ε : ℝ := A / (2 * (n + 1)) with hε
  have hε0 : 0 < ε := by positivity
  let m : Fin (n + 1) → ℝ := fun i => 1 + ε - if i = j then A else 0
  have hmsum : 1 + ∑ i, m i = n + 2 - A / 2 := by
    simp only [m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
    push_cast
    rw [hε]; field_simp; ring
  have hmC : ∀ i, ∀ x ∈ C, -m i < bc p i x := by
    intro i x hx
    by_cases hi : i = j
    · subst hi
      have : bc p i x0 ≤ bc p i x := hmin hx
      simp only [m, ite_true]; linarith
    · simp only [m, hi, ite_false]; linarith [(abs_le.1 (habs i x hx)).1]
  let O : Fin (n + 1) → Set ((Fin (n + 1) → E n) × E n) := fun i =>
    {q | dd q.1 ≠ 0} ∩ (fun q => bc q.1 i q.2) ⁻¹' Ioi (-m i)
  have hO : ∀ i, IsOpen (O i) := by
    intro i
    have h1 : IsOpen {q : (Fin (n + 1) → E n) × E n | dd q.1 ≠ 0} :=
      isOpen_ne_fun (dd_cont.comp continuous_fst) continuous_const
    refine ContinuousOn.isOpen_inter_preimage ?_ h1 isOpen_Ioi
    exact (bc_num_cont i).continuousOn.div (dd_cont.comp continuous_fst).continuousOn
      fun q hq => hq
  obtain ⟨η, hη, hsub⟩ := (isCompact_singleton (x := p).prod hC).exists_thickening_subset_open
    (isOpen_iInter_of_finite hO) (by
      rintro ⟨q, x⟩ ⟨hq, hx⟩
      rw [mem_singleton_iff] at hq
      simp only at hq hx
      subst hq
      exact mem_iInter.2 fun i => ⟨hdv, hmC i x hx⟩)
  refine ⟨n + 2 - A / 2, by linarith, η, hη, fun D h1 h2 => ?_⟩
  choose p' hp'D hp' using fun i => h1 (p i) (hpC i)
  have key : ∀ x ∈ D, ∀ i, (p', x) ∈ O i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h2 x hx
    refine mem_iInter.1 (hsub (mem_thickening_iff.2 ⟨(p, y), ⟨rfl, hy⟩, ?_⟩))
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff hη).2 fun i => by rw [dist_comm]; exact hp' i) hxy
  exact ⟨p', m, hp'D, (key _ (hp'D 0) 0).1, fun i x hx => (key x hx i).2.le,
    by rw [hmsum]; linarith, hmsum.le⟩

/-! ### Affine normalisation -/

lemma affine_comb (a : E n →ᵃ[ℝ] E n) {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1)
    (p : ι → E n) : a (∑ i, w i • p i) = ∑ i, w i • a (p i) := by
  have h : ∀ x, a x = a.linear x + a 0 := fun x => congrFun a.decomp x
  rw [h, map_sum]
  simp_rw [h (p _), smul_add, map_smul]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

lemma exists_equiv {p q : Fin (n + 1) → E n} (hp : AffineIndependent ℝ p)
    (hq : AffineIndependent ℝ q) : ∃ a : E n ≃ᵃ[ℝ] E n, ∀ i, a (p i) = q i := by
  have aux : ∀ {p : Fin (n + 1) → E n}, AffineIndependent ℝ p →
      ∃ b : Module.Basis (Fin n) ℝ (E n), ∀ i, b i = p i.succ - p 0 := by
    intro p hp
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hp
    have h2 : LinearIndependent ℝ fun i : Fin n => p i.succ - p 0 :=
      h1.comp (fun i : Fin n => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin (n + 1) // x ≠ 0}))
        (fun i k h => Fin.succ_injective _ (congrArg Subtype.val h))
    by_cases hn : n = 0
    · subst hn
      exact ⟨(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis, fun i => i.elim0⟩
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact ⟨basisOfLinearIndependentOfCardEqFinrank h2 (by simp), fun i => by simp⟩
  obtain ⟨b, hb⟩ := aux hp
  obtain ⟨b', hb'⟩ := aux hq
  let e := b.equiv b' (Equiv.refl _)
  refine ⟨((AffineEquiv.constVAdd ℝ (E n) (-p 0)).trans e.toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ (E n) (q 0)), fun i => ?_⟩
  have h3 : ∀ x, (((AffineEquiv.constVAdd ℝ (E n) (-p 0)).trans e.toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ (E n) (q 0))) x = q 0 + e (x - p 0) := fun x => by
      simp [sub_eq_neg_add]
  rw [h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [← hb i, Module.Basis.equiv_apply, Equiv.refl_apply, hb']; abel

lemma exists_std (n : ℕ) : ∃ s : Fin (n + 1) → E n, AffineIndependent ℝ s := by
  refine ⟨Fin.cons 0 fun i => EuclideanSpace.basisFun (Fin n) ℝ i, dd_iff.1 ?_⟩
  rw [dd, dt_indep, Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∀ k : Fin n, g k.succ = 0 := by
    intro k
    have := congrFun hg k.succ
    simpa [lft, Finset.sum_apply, Fin.sum_univ_succ, Pi.single_apply] using this
  have h0 := congrFun hg 0
  simp [lft, Finset.sum_apply, Fin.sum_univ_succ, h1] at h0
  exact fun i => Fin.cases h0 h1 i

lemma exists_fam (C : Body n) {s : Fin (n + 1) → E n} (hs : AffineIndependent ℝ s) :
    ∃ p : Fin (n + 1) → E n, (∀ i, p i ∈ C.carrier) ∧ AffineIndependent ℝ p := by
  obtain ⟨c, hc⟩ := C.interior_nonempty
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hR : 0 ≤ ∑ i, ‖s i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  set R := ∑ i, ‖s i‖
  have hr : 0 < ε / (R + 1) := by positivity
  refine ⟨fun i => scal c (ε / (R + 1)) hr.ne' (s i), fun i => ?_, ?_⟩
  · refine interior_subset (hb ?_)
    change dist (scal c (ε / (R + 1)) hr.ne' (s i)) c < ε
    rw [scal_apply, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have : ‖s i‖ ≤ R := Finset.single_le_sum (f := fun i => ‖s i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ i)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · exact (AffineEquiv.affineIndependent_iff (scal c (ε / (R + 1)) hr.ne')).2 hs

open TopologicalSpace in
/-- Convex compact sets in a ball which contain the points `s i`. -/
def KK (s : Fin (n + 1) → E n) (R : ℝ) : Set (NonemptyCompacts (E n)) :=
  {L | (L : Set (E n)) ⊆ closedBall 0 R} ∩
    {L | Convex ℝ (L : Set (E n)) ∧ range s ⊆ (L : Set (E n))}


open TopologicalSpace in
lemma near_pt {L M : NonemptyCompacts (E n)} {η : ℝ} (h : dist L M < η) {x : E n}
    (hx : x ∈ (L : Set (E n))) : ∃ y ∈ (M : Set (E n)), dist x y < η :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty M.nonempty
      L.isCompact.isBounded M.isCompact.isBounded)

open TopologicalSpace in
lemma KK_compact (s0 : Fin (n + 1) → E n) (R : ℝ) : IsCompact (KK s0 R) := by
  refine (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : E n) R)).inter_right ?_
  rw [← closure_subset_iff_isClosed]
  intro L hL
  rw [Metric.mem_closure_iff] at hL
  have hLc : IsClosed (L : Set (E n)) := L.isCompact.isClosed
  constructor
  · intro x hx y hy s t hs ht hst
    rw [← hLc.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨M, ⟨hM, -⟩, hLM⟩ := hL (η / 2) (by linarith)
    obtain ⟨x', hx', h1⟩ := near_pt hLM hx
    obtain ⟨y', hy', h2⟩ := near_pt hLM hy
    obtain ⟨z, hz, h3⟩ := near_pt (by rwa [dist_comm] at hLM) (hM hx' hy' hs ht hst)
    refine ⟨z, hz, ?_⟩
    have h4 : dist (s • x + t • y) (s • x' + t • y') ≤ η / 2 := by
      rw [dist_eq_norm] at h1 h2 ⊢
      have : s • x + t • y - (s • x' + t • y') = s • (x - x') + t • (y - y') := by module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
        abs_of_nonneg ht]
      nlinarith
    linarith [dist_triangle (s • x + t • y) (s • x' + t • y') z]
  · intro y hy
    change y ∈ (L : Set (E n))
    rw [← hLc.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨M, ⟨-, hM⟩, hLM⟩ := hL η hη
    exact near_pt (by rwa [dist_comm] at hLM) (hM hy)

open TopologicalSpace in
lemma uniform_good {s : Fin (n + 1) → E n} (hs : AffineIndependent ℝ s) (R : ℝ) :
    ∃ c : ℝ, c < n + 2 ∧ ∀ D ∈ KK s R, Good (D : Set (E n)) c := by
  have mono : ∀ {D : Set (E n)} {c c' : ℝ}, Good D c → c ≤ c' → Good D c' := by
    rintro D c c' ⟨p, m, h1, h2, h3, h4, h5⟩ h
    exact ⟨p, m, h1, h2, h3, h4, h5.trans h⟩
  refine (KK_compact s R).induction_on
    (p := fun S => ∃ c : ℝ, c < n + 2 ∧ ∀ D ∈ S, Good (D : Set (E n)) c) ?_ ?_ ?_ ?_
  · exact ⟨0, by positivity, by simp⟩
  · rintro S S' hSS ⟨c, hc, h⟩
    exact ⟨c, hc, fun D hD => h D (hSS hD)⟩
  · rintro S S' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨max c c', max_lt hc hc', ?_⟩
    rintro D (hD | hD)
    · exact mono (h D hD) (le_max_left _ _)
    · exact mono (h' D hD) (le_max_right _ _)
  · intro C hC
    obtain ⟨c, hc, η, hη, h⟩ := core_uniform C.isCompact (fun i => hC.2.2 ⟨i, rfl⟩) (dd_iff.2 hs)
    refine ⟨ball C η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds C hη), c, hc, fun D hD => ?_⟩
    rw [mem_ball] at hD
    exact h D (fun x hx => near_pt (by rwa [dist_comm] at hD) hx) (fun y hy => near_pt hD hy)

lemma normalise (C : Body n) {s : Fin (n + 1) → E n} (hs : AffineIndependent ℝ s) :
    ∃ a : E n ≃ᵃ[ℝ] E n, a '' C.carrier ⊆ closedBall 0 (∑ i, ‖s i‖) ∧
      range s ⊆ a '' C.carrier := by
  obtain ⟨p0, hp0, hi0⟩ := exists_fam C hs
  have h2 : IsCompact (Set.univ.pi fun _ : Fin (n + 1) => C.carrier) :=
    isCompact_univ_pi fun _ => C.isCompact
  obtain ⟨p, hp, hmax⟩ := h2.exists_isMaxOn ⟨p0, fun i _ => hp0 i⟩ dd_cont.abs.continuousOn
  have hp' : ∀ i, p i ∈ C.carrier := fun i => hp i (mem_univ i)
  have hd : dd p ≠ 0 := abs_pos.1 ((abs_pos.2 (dd_iff.2 hi0)).trans_le
    (hmax (fun i _ => hp0 i)))
  obtain ⟨a, ha⟩ := exists_equiv (dd_iff.1 hd) hs
  refine ⟨a, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h3 := affine_comb (a : E n →ᵃ[ℝ] E n) (fun i => bc p i x) (bc_sum hd x) p
    rw [bc_comb hd x] at h3
    simp only [AffineEquiv.coe_toAffineMap, ha] at h3
    rw [mem_closedBall, dist_zero_right, h3]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h4 : |bc p i x| ≤ 1 := by
      rw [bc, abs_div, div_le_one (abs_pos.2 hd)]
      have h5 : Function.update (fun i => lft (p i)) i (lft x) =
          fun k => lft (Function.update p i x k) := by
        ext1 k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [h5]
      refine hmax (a := Function.update p i x) fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simpa using hx
      · simpa [hk] using hp' k
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) h4
  · rintro _ ⟨i, rfl⟩
    exact ⟨p i, hp' i, ha i⟩

theorem solution : Statement := by
  intro n hn
  obtain ⟨s, hs⟩ := exists_std n
  obtain ⟨c, hc, h⟩ := uniform_good hs (∑ i, ‖s i‖)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨max c (n + 1), max_lt hc (by linarith), fun C T => ?_⟩
  rintro ⟨q, hq, hT⟩
  obtain ⟨a, ha1, ha2⟩ := normalise C hs
  have hconv : Convex ℝ (a '' C.carrier) := C.convex.affine_image (a : E n →ᵃ[ℝ] E n)
  have hcomp : IsCompact (a '' C.carrier) :=
    C.isCompact.image a.toAffineMap.continuous_of_finiteDimensional
  have hgood := h ⟨⟨a '' C.carrier, hcomp⟩, (range_nonempty s).mono ha2⟩ ⟨ha1, hconv, ha2⟩
  obtain ⟨p, hp, hrel⟩ := hgood.rel hconv
  obtain ⟨b, hb⟩ := exists_equiv hp hq
  have hTb : T.carrier = b '' convexHull ℝ (range p) := by
    rw [hT]
    have h1 := AffineMap.image_convexHull (b : E n →ᵃ[ℝ] E n) (range p)
    rw [AffineEquiv.coe_toAffineMap] at h1
    rw [h1, ← range_comp]
    congr 2
    ext1 i
    exact (hb i).symm
  have h1 : Rel T.carrier C.carrier c := by
    rw [hTb]
    simpa using ((Rel.image _ b).trans hrel).trans (Rel.image C.carrier a)
  have hTne : T.carrier.Nonempty := T.interior_nonempty.mono interior_subset
  exact dBM_le (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    (h1.mono T.convex hTne (le_max_left _ _))

end Swarm
