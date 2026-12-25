import Mathlib

namespace Swarm

open Set

/-- The Euclidean space `E^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A projective transformation of `E^n`, formula (81) of the paper: it is given by an invertible linear
map `u` of `ℝ × E^n` with `⟨u e₀, e₀⟩ = 1`, where `e₀ = (1, 0)` and `E^n` is identified with the
hyperplane `{1} × E^n`. -/
structure ProjTrans (n : ℕ) where
  /-- the invertible linear map of `ℝ^{n+1} = ℝ × E^n` -/
  u : (ℝ × E n) ≃ₗ[ℝ] (ℝ × E n)
  /-- the normalization `⟨u e₀, e₀⟩ = 1` -/
  normalized : (u (1, 0)).1 = 1

/-- The denominator `⟨u x, e₀⟩` of formula (81) at the point `x`, that is `(1, x)`, of `E^n`. -/
def ProjTrans.den {n : ℕ} (Φ : ProjTrans n) (x : E n) : ℝ := (Φ.u (1, x)).1

/-- The value `Φ(x) = u x / ⟨u x, e₀⟩`, read in `E^n`. It is meaningful where `Φ.den x ≠ 0`. -/
noncomputable def ProjTrans.app {n : ℕ} (Φ : ProjTrans n) (x : E n) : E n :=
  (Φ.den x)⁻¹ • (Φ.u (1, x)).2

/-- `Φ` is defined on all of `K` (no point of `K` is sent to infinity), i.e. `Φ(K) ⊂ E^n`. -/
def ProjTrans.DefinedOn {n : ℕ} (Φ : ProjTrans n) (K : Set (E n)) : Prop :=
  ∀ x ∈ K, Φ.den x ≠ 0

/-- `lam` is admissible in (82), as witnessed by the projective transformations `Φ`, `Ψ` and the homothety
with center `p` and ratio `lam > 0`: `Φ(D) ⊂ Ψ(C) ⊂ h_lam(Φ(D))`. -/
def Witness {n : ℕ} (C D : ConvexBody (E n)) (Φ Ψ : ProjTrans n) (p : E n) (lam : ℝ) : Prop :=
  0 < lam ∧ Φ.DefinedOn D ∧ Ψ.DefinedOn C ∧
    Φ.app '' (D : Set (E n)) ⊆ Ψ.app '' (C : Set (E n)) ∧
    Ψ.app '' (C : Set (E n)) ⊆ AffineMap.homothety p lam '' (Φ.app '' (D : Set (E n)))

/-- The projective Banach-Mazur distance `d_π(C, D)` of formula (82). -/
noncomputable def projDist {n : ℕ} (C D : ConvexBody (E n)) : ℝ :=
  sInf {lam : ℝ | ∃ (Φ Ψ : ProjTrans n) (p : E n), Witness C D Φ Ψ p lam}

/-- Problem 44 of M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing
convex bodies", arXiv:2611.21947, read as an assertion: for all convex bodies `C`, `D` (compact, convex,
nonempty interior) of `E^n`, `n ≥ 1`, the infimum in (82) defining the projective Banach-Mazur distance
is attained. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ C D : ConvexBody (E n),
    (interior (C : Set (E n))).Nonempty → (interior (D : Set (E n))).Nonempty →
      ∃ (Φ Ψ : ProjTrans n) (p : E n), Witness C D Φ Ψ p (projDist C D)

variable {n : ℕ}

lemma u_eq (Φ : ProjTrans n) {x : E n} (h : Φ.den x ≠ 0) :
    Φ.u (1, x) = Φ.den x • ((1 : ℝ), Φ.app x) := by
  ext1
  · simp [ProjTrans.den]
  · simp [ProjTrans.app, smul_smul, h]

lemma den_comb (Φ : ProjTrans n) (a b : E n) {s t : ℝ} (hst : s + t = 1) :
    Φ.den (s • a + t • b) = s * Φ.den a + t * Φ.den b := by
  have : ((1 : ℝ), s • a + t • b) = s • ((1 : ℝ), a) + t • ((1 : ℝ), b) := by
    ext1 <;> simp [hst]
  simp only [ProjTrans.den, this, map_add, map_smul]
  simp

/-- the denominator has constant sign on a convex set -/
lemma den_mul_pos (Φ : ProjTrans n) {K : Set (E n)} (hK : Convex ℝ K) (h : Φ.DefinedOn K)
    {a b : E n} (ha : a ∈ K) (hb : b ∈ K) : 0 < Φ.den a * Φ.den b := by
  by_contra hneg
  have h0 := h a ha
  have h1 := h b hb
  have hlt : Φ.den a * Φ.den b < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero h0 h1)
  have hd : Φ.den b - Φ.den a ≠ 0 := by
    intro h2
    have : Φ.den b = Φ.den a := by linarith
    rw [this] at hlt
    nlinarith [mul_self_nonneg (Φ.den a)]
  have hsq : 0 < (Φ.den b - Φ.den a) ^ 2 := by positivity
  have hs : 0 ≤ Φ.den b / (Φ.den b - Φ.den a) := by
    have : Φ.den b / (Φ.den b - Φ.den a)
      = (Φ.den b * (Φ.den b - Φ.den a)) / (Φ.den b - Φ.den a) ^ 2 := by field_simp
    rw [this]; apply div_nonneg _ hsq.le; nlinarith [mul_self_nonneg (Φ.den b)]
  have ht : 0 ≤ -Φ.den a / (Φ.den b - Φ.den a) := by
    have : -Φ.den a / (Φ.den b - Φ.den a)
      = (-Φ.den a * (Φ.den b - Φ.den a)) / (Φ.den b - Φ.den a) ^ 2 := by field_simp
    rw [this]; apply div_nonneg _ hsq.le; nlinarith [mul_self_nonneg (Φ.den a)]
  have hst : Φ.den b / (Φ.den b - Φ.den a) + -Φ.den a / (Φ.den b - Φ.den a) = 1 := by
    field_simp; ring
  apply h _ (hK ha hb hs ht hst)
  rw [den_comb Φ a b hst]
  field_simp; ring

lemma app_inj (Φ : ProjTrans n) {a b : E n} (ha : Φ.den a ≠ 0) (hb : Φ.den b ≠ 0)
    (h : Φ.app a = Φ.app b) : a = b := by
  have h1 := u_eq Φ ha
  have h2 := u_eq Φ hb
  rw [← h] at h2
  have h3 : Φ.u ((Φ.den b) • ((1 : ℝ), a)) = Φ.u ((Φ.den a) • ((1 : ℝ), b)) := by
    rw [map_smul, map_smul, h1, h2, smul_smul, smul_smul, mul_comm]
  have h4 := Φ.u.injective h3
  have h5 : Φ.den b = Φ.den a := by simpa using congrArg Prod.fst h4
  have h6 : Φ.den b • a = Φ.den a • b := by simpa using congrArg Prod.snd h4
  rw [h5] at h6
  exact smul_right_injective _ ha h6

/-- projective maps send open segments into open segments -/
lemma app_openSegment (Φ : ProjTrans n) {K : Set (E n)} (hK : Convex ℝ K) (h : Φ.DefinedOn K)
    {a b x : E n} (ha : a ∈ K) (hb : b ∈ K) (hx : x ∈ openSegment ℝ a b) :
    Φ.app x ∈ openSegment ℝ (Φ.app a) (Φ.app b) := by
  have hxK : x ∈ K := hK.openSegment_subset ha hb hx
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  have hda := h a ha
  have hdb := h b hb
  have hdx := h _ hxK
  have pa := den_mul_pos Φ hK h ha hxK
  have pb := den_mul_pos Φ hK h hb hxK
  have hc := den_comb Φ a b hst
  set x := s • a + t • b with hxdef
  have hu : ((1 : ℝ), x) = s • ((1 : ℝ), a) + t • ((1 : ℝ), b) := by
    ext1 <;> simp [hst, hxdef]
  have e : (Φ.u (1, x)).2 = (s * Φ.den a) • Φ.app a + (t * Φ.den b) • Φ.app b := by
    rw [hu, map_add, map_smul, map_smul, u_eq Φ hda, u_eq Φ hdb]
    simp [smul_smul]
  refine ⟨s * Φ.den a / Φ.den x, t * Φ.den b / Φ.den x, ?_, ?_, ?_, ?_⟩
  · have : s * Φ.den a / Φ.den x = s * (Φ.den a * Φ.den x) / (Φ.den x) ^ 2 := by field_simp
    rw [this]; positivity
  · have : t * Φ.den b / Φ.den x = t * (Φ.den b * Φ.den x) / (Φ.den x) ^ 2 := by field_simp
    rw [this]; positivity
  · rw [← add_div, ← hc, div_self hdx]
  · conv_rhs => rw [ProjTrans.app, e]
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> ring

/-- and conversely -/
lemma openSegment_of_app (Φ : ProjTrans n) {K : Set (E n)} (hK : Convex ℝ K) (h : Φ.DefinedOn K)
    {a b x : E n} (ha : a ∈ K) (hb : b ∈ K) (hxK : x ∈ K)
    (hx : Φ.app x ∈ openSegment ℝ (Φ.app a) (Φ.app b)) : x ∈ openSegment ℝ a b := by
  obtain ⟨s, t, hs, ht, hst, hx⟩ := hx
  have hda := h a ha
  have hdb := h b hb
  have hdx := h _ hxK
  have pa := den_mul_pos Φ hK h ha hxK
  have pb := den_mul_pos Φ hK h hb hxK
  have key : ((1 : ℝ), x) = (s * Φ.den x / Φ.den a) • ((1 : ℝ), a)
      + (t * Φ.den x / Φ.den b) • ((1 : ℝ), b) := by
    apply Φ.u.injective
    rw [map_add, map_smul, map_smul, u_eq Φ hda, u_eq Φ hdb, u_eq Φ hdx, ← hx, smul_smul, smul_smul,
      div_mul_cancel₀ _ hda, div_mul_cancel₀ _ hdb]
    ext1
    · simp; rw [← add_mul, hst, one_mul]
    · simp [smul_smul, mul_comm]
  refine ⟨s * Φ.den x / Φ.den a, t * Φ.den x / Φ.den b, ?_, ?_, ?_, ?_⟩
  · have : s * Φ.den x / Φ.den a = s * (Φ.den a * Φ.den x) / (Φ.den a) ^ 2 := by field_simp
    rw [this]; positivity
  · have : t * Φ.den x / Φ.den b = t * (Φ.den b * Φ.den x) / (Φ.den b) ^ 2 := by field_simp
    rw [this]; positivity
  · simpa using (congrArg Prod.fst key).symm
  · simpa using (congrArg Prod.snd key).symm

/-- Projectively equivalent convex sets: the number of extreme points does not go up. -/
lemma encard_extreme_le (Φ Ψ : ProjTrans n) {C D : Set (E n)} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h1 : Φ.DefinedOn D) (h2 : Ψ.DefinedOn C) (he : Φ.app '' D = Ψ.app '' C) :
    (C.extremePoints ℝ).encard ≤ (D.extremePoints ℝ).encard := by
  have hex : ∀ x ∈ C, ∃ y ∈ D, Φ.app y = Ψ.app x := fun x hx => by
    have : Ψ.app x ∈ Φ.app '' D := he ▸ mem_image_of_mem _ hx
    exact this
  choose! f hf hf' using hex
  apply Set.encard_le_encard_of_injOn (f := f)
  · intro x hx
    rw [mem_extremePoints_iff_left] at hx ⊢
    refine ⟨hf x hx.1, fun a ha b hb hab => ?_⟩
    obtain ⟨a', ha', ea⟩ : Φ.app a ∈ Ψ.app '' C := he ▸ mem_image_of_mem _ ha
    obtain ⟨b', hb', eb⟩ : Φ.app b ∈ Ψ.app '' C := he ▸ mem_image_of_mem _ hb
    have h3 := app_openSegment Φ hD h1 ha hb hab
    rw [hf' x hx.1, ← ea, ← eb] at h3
    have h4 := hx.2 a' ha' b' hb' (openSegment_of_app Ψ hC h2 ha' hb' hx.1 h3)
    apply app_inj Φ (h1 a ha) (h1 _ (hf x hx.1))
    rw [hf' x hx.1, ← ea, h4]
  · intro x hx y hy hxy
    apply app_inj Ψ (h2 x hx.1) (h2 y hy.1)
    rw [← hf' x hx.1, ← hf' y hy.1, hxy]

/-- An admissible ratio is at least one. -/
lemma one_le_of_witness {C D : ConvexBody (E n)} (hn : 1 ≤ n)
    (hDi : (interior (D : Set (E n))).Nonempty) {Φ Ψ : ProjTrans n} {p : E n} {lam : ℝ}
    (h : Witness C D Φ Ψ p lam) : 1 ≤ lam := by
  obtain ⟨hl, h1, h2, h3, h4⟩ := h
  set S := Φ.app '' (D : Set (E n)) with hS
  have hsub : S ⊆ AffineMap.homothety p lam '' S := h3.trans h4
  have hcont : ContinuousOn Φ.app (D : Set (E n)) := by
    have hu : Continuous fun x : E n => Φ.u ((1 : ℝ), x) :=
      (LinearMap.continuous_of_finiteDimensional Φ.u.toLinearMap).comp (by fun_prop)
    unfold ProjTrans.app
    exact (ContinuousOn.inv₀ (hu.fst.continuousOn) h1).smul hu.snd.continuousOn
  have hSc : IsCompact S := D.isCompact.image_of_continuousOn hcont
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have hDnt : (D : Set (E n)).Nontrivial := by
    obtain ⟨x, hx⟩ := hDi
    exact (infinite_of_mem_nhds x (mem_interior_iff_mem_nhds.1 hx)).nontrivial
  have hSnt : S.Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := hDnt
    exact ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb,
      fun e => hab (app_inj Φ (h1 a ha) (h1 b hb) e)⟩
  have hpos : 0 < Metric.diam S := Metric.diam_pos hSnt hSc.isBounded
  have hle : Metric.diam S ≤ lam * Metric.diam S := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := hsub hx
    obtain ⟨y', hy', rfl⟩ := hsub hy
    have : dist (AffineMap.homothety p lam x') (AffineMap.homothety p lam y') = lam * dist x' y' := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, dist_add_right, dist_smul₀,
        dist_sub_right, Real.norm_of_nonneg hl.le]
    rw [this]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hSc.isBounded hx' hy') hl.le
  nlinarith

/-! ### The example -/

/-- the vector `(1, …, 1)` -/
noncomputable def oneV (n : ℕ) : E n := WithLp.toLp 2 (fun _ => 1)

/-- the vertices of the standard simplex -/
noncomputable def vD (n : ℕ) : Set (E n) := insert 0 (range fun i : Fin n => EuclideanSpace.single i (1 : ℝ))

/-- the vertices of the simplex and `(1, …, 1)` -/
noncomputable def vC (n : ℕ) : Set (E n) := insert (oneV n) (vD n)

lemma vD_finite : (vD n).Finite := (finite_range _).insert _
lemma vC_finite : (vC n).Finite := vD_finite.insert _

/-- The standard simplex (for `n = 2` a triangle). -/
noncomputable def bD (n : ℕ) : ConvexBody (E n) where
  carrier := convexHull ℝ (vD n)
  convex' := convex_convexHull _ _
  isCompact' := vD_finite.isCompact_convexHull (𝕜 := ℝ)
  nonempty' := ⟨0, subset_convexHull _ _ (mem_insert _ _)⟩

/-- The convex hull of the standard simplex and `(1, …, 1)` (for `n = 2` a square). -/
noncomputable def bC (n : ℕ) : ConvexBody (E n) where
  carrier := convexHull ℝ (vC n)
  convex' := convex_convexHull _ _
  isCompact' := vC_finite.isCompact_convexHull (𝕜 := ℝ)
  nonempty' := ⟨oneV n, subset_convexHull _ _ (mem_insert _ _)⟩

lemma coe_bD : (bD n : Set (E n)) = convexHull ℝ (vD n) := rfl
lemma coe_bC : (bC n : Set (E n)) = convexHull ℝ (vC n) := rfl

/-- the sum of the coordinates, as a linear map -/
noncomputable def sig (n : ℕ) : E n →ₗ[ℝ] ℝ := ∑ i, (EuclideanSpace.proj i : E n →L[ℝ] ℝ).toLinearMap

lemma sig_apply (x : E n) : sig n x = ∑ i, x i := by simp [sig]

/-- `{x ≥ 0, ∑ x_i ≤ c}` -/
def box (n : ℕ) (c : ℝ) : Set (E n) := {x | (∀ i, 0 ≤ x i) ∧ sig n x ≤ c}

lemma box_convex (c : ℝ) : Convex ℝ (box n c) := by
  intro x hx y hy s t hs ht hst
  refine ⟨fun i => ?_, ?_⟩
  · have := hx.1 i; have := hy.1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx.2 hs
    have h2 := mul_le_mul_of_nonneg_left hy.2 ht
    have : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    linarith

lemma sig_single (i : Fin n) : sig n (EuclideanSpace.single i (1 : ℝ)) = 1 := by
  simp [sig_apply]

lemma sig_one : sig n (oneV n) = n := by simp [sig_apply, oneV]

lemma single_nonneg (i j : Fin n) : 0 ≤ (EuclideanSpace.single i (1 : ℝ) : E n) j := by
  by_cases h : j = i <;> simp [h]

lemma vD_subset_box : vD n ⊆ box n 1 := by
  rintro x (rfl | ⟨i, rfl⟩)
  · exact ⟨fun i => by simp, by simp⟩
  · exact ⟨single_nonneg i, (sig_single i).le⟩

lemma bC_subset_box (hn : 1 ≤ n) : (bC n : Set (E n)) ⊆ box n n := by
  apply convexHull_min _ (box_convex _)
  rintro x (rfl | hx)
  · exact ⟨fun i => by simp [oneV], sig_one.le⟩
  · exact ⟨(vD_subset_box hx).1, (vD_subset_box hx).2.trans (by exact_mod_cast hn)⟩

lemma bD_eq_box : (bD n : Set (E n)) = box n 1 := by
  apply Subset.antisymm (convexHull_min vD_subset_box (box_convex _))
  intro x hx
  have hc : Convex ℝ (convexHull ℝ (vD n)) := convex_convexHull _ _
  have e : x = ∑ o : Option (Fin n), (o.elim (1 - sig n x) fun i => x i) •
      (o.elim 0 fun i => EuclideanSpace.single i (1 : ℝ) : E n) := by
    rw [Fintype.sum_option]
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  apply hc.sum_mem
  · rintro (_ | i) _
    · simpa using hx.2
    · simpa using hx.1 i
  · rw [Fintype.sum_option]; simp [sig_apply]
  · rintro (_ | i) _
    · exact subset_convexHull _ _ (mem_insert _ _)
    · exact subset_convexHull _ _ (mem_insert_of_mem _ ⟨i, rfl⟩)

lemma bD_subset_bC : (bD n : Set (E n)) ⊆ bC n := convexHull_mono (subset_insert _ _)

lemma bD_interior (hn : 1 ≤ n) : (interior (bD n : Set (E n))).Nonempty := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨WithLp.toLp 2 (fun _ => 1 / (2 * n : ℝ)), ?_⟩
  have ho : IsOpen {x : E n | (∀ i, 0 < x i) ∧ ∑ i, x i < 1} := by
    rw [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  refine interior_maximal ?_ ho ⟨fun i => by simp; positivity, ?_⟩
  · rw [bD_eq_box]
    exact fun x hx => ⟨fun i => (hx.1 i).le, by rw [sig_apply]; exact hx.2.le⟩
  · simp; field_simp; norm_num

lemma notMem_hull (f : E n →ₗ[ℝ] ℝ) {S : Set (E n)} {v : E n} (h : ∀ w ∈ S, f w < f v) :
    v ∉ convexHull ℝ S := by
  intro hv
  have : convexHull ℝ S ⊆ {w | f w < f v} :=
    convexHull_min h (convex_halfSpace_lt f.isLinear _)
  exact lt_irrefl (f v) (this hv)

lemma extreme_of_notMem {S : Set (E n)} (hS : S.Finite)
    (h : ∀ v ∈ S, v ∉ convexHull ℝ (S \ {v})) : (convexHull ℝ S).extremePoints ℝ = S := by
  apply Subset.antisymm extremePoints_convexHull_subset
  intro v hv
  by_contra hne
  have hsub : (convexHull ℝ S).extremePoints ℝ ⊆ S \ {v} := fun w hw =>
    ⟨extremePoints_convexHull_subset hw, fun e => hne (e ▸ hw)⟩
  have hfin : (S \ {v}).Finite := hS.subset sdiff_subset
  have hkm := closure_convexHull_extremePoints (hS.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ S)
  have hc : IsClosed (convexHull ℝ (S \ {v})) := hfin.isClosed_convexHull (𝕜 := ℝ)
  apply h v hv
  have : closure (convexHull ℝ ((convexHull ℝ S).extremePoints ℝ)) ⊆ convexHull ℝ (S \ {v}) :=
    closure_minimal (convexHull_mono hsub) hc
  rw [hkm] at this
  exact this (subset_convexHull _ _ hv)

lemma extreme_bC (hn : 2 ≤ n) : (bC n : Set (E n)).extremePoints ℝ = vC n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [coe_bC]
  refine extreme_of_notMem vC_finite ?_
  rintro v (rfl | rfl | ⟨k, rfl⟩)
  · apply notMem_hull (sig n)
    rintro w ⟨rfl | rfl | ⟨i, rfl⟩, hw⟩
    · exact absurd rfl hw
    · rw [sig_one, map_zero]; linarith
    · rw [sig_one]; simp only [sig_single]; linarith
  · apply notMem_hull (-sig n)
    rintro w ⟨rfl | rfl | ⟨i, rfl⟩, hw⟩
    · simp only [LinearMap.neg_apply, sig_one, map_zero]; linarith
    · exact absurd rfl hw
    · simp only [LinearMap.neg_apply, sig_single, map_zero]; linarith
  · apply notMem_hull ((2 : ℝ) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ).toLinearMap - sig n)
    rintro w ⟨rfl | rfl | ⟨i, rfl⟩, hw⟩
    · have h1 := sig_one (n := n)
      simp [sig_single, oneV] at h1 ⊢; linarith
    · simp [sig_single]
    · have hik : i ≠ k := by rintro rfl; exact hw rfl
      simp [sig_single, hik.symm]

lemma encard_vC (hn : 2 ≤ n) : (vC n).encard = (vD n).encard + 1 := by
  apply encard_insert_of_notMem
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  intro h
  have := (vD_subset_box h).2
  rw [sig_one] at this; linarith

/-- the identity -/
def idP (n : ℕ) : ProjTrans n := ⟨LinearEquiv.refl ℝ _, rfl⟩

lemma idP_app (x : E n) : (idP n).app x = x := by simp [idP, ProjTrans.app, ProjTrans.den]

/-- the map `x ↦ (1+g) x / (1 + g ∑ x_i)` -/
noncomputable def psi (n : ℕ) (g : ℝ) (hg : 0 < g) : ProjTrans n where
  u := LinearEquiv.ofLinearMap
    (((LinearMap.fst ℝ ℝ (E n)) + g • (sig n ∘ₗ LinearMap.snd ℝ ℝ (E n))).prod
      ((1 + g) • LinearMap.snd ℝ ℝ (E n)))
    (((LinearMap.fst ℝ ℝ (E n)) - (g / (1 + g)) • (sig n ∘ₗ LinearMap.snd ℝ ℝ (E n))).prod
      ((1 + g)⁻¹ • LinearMap.snd ℝ ℝ (E n)))
    (by
      have : (1 + g) ≠ 0 := by positivity
      apply LinearMap.ext; rintro ⟨t, x⟩
      ext1
      · simp; field_simp; ring
      · simp [smul_smul, this])
    (by
      have : (1 + g) ≠ 0 := by positivity
      apply LinearMap.ext; rintro ⟨t, x⟩
      ext1
      · simp; field_simp; ring
      · simp [smul_smul, this])
  normalized := by simp

lemma psi_den (g : ℝ) (hg : 0 < g) (x : E n) : (psi n g hg).den x = 1 + g * sig n x := by
  simp [psi, ProjTrans.den]

lemma psi_app (g : ℝ) (hg : 0 < g) (x : E n) :
    (psi n g hg).app x = ((1 + g) / (1 + g * sig n x)) • x := by
  rw [ProjTrans.app, psi_den]
  simp [psi, smul_smul, div_eq_inv_mul]

lemma sig_nonneg {c : ℝ} {x : E n} (hx : x ∈ box n c) : 0 ≤ sig n x := by
  rw [sig_apply]; exact Finset.sum_nonneg fun i _ => hx.1 i

/-- The ratio `n(1+g)/(1+ng)` is admissible. -/
lemma witness_psi (hn : 1 ≤ n) (g : ℝ) (hg : 0 < g) :
    Witness (bC n) (bD n) (idP n) (psi n g hg) 0 (n * (1 + g) / (1 + n * g)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 < n * (1 + g) / (1 + n * g) := by positivity
  refine ⟨hl, fun x _ => by simp [idP, ProjTrans.den], ?_, ?_, ?_⟩
  · intro x hx
    have := sig_nonneg (bC_subset_box hn hx)
    rw [psi_den]; positivity
  · rintro _ ⟨y, hy, rfl⟩
    rw [idP_app]
    rw [bD_eq_box] at hy
    have h0 := sig_nonneg hy
    have h1 := hy.2
    have hd : 0 < 1 + g - g * sig n y := by nlinarith
    refine ⟨(1 + g - g * sig n y)⁻¹ • y, bD_subset_bC ?_, ?_⟩
    · rw [bD_eq_box]
      refine ⟨fun i => ?_, ?_⟩
      · have := hy.1 i
        simp only [PiLp.smul_apply, smul_eq_mul]; positivity
      · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hd]; nlinarith
    · rw [psi_app, smul_smul, map_smul, smul_eq_mul]
      have : (1 + g) / (1 + g * ((1 + g - g * sig n y)⁻¹ * sig n y)) * (1 + g - g * sig n y)⁻¹ = 1 := by
        have h2 : 1 + g * ((1 + g - g * sig n y)⁻¹ * sig n y) = (1 + g) / (1 + g - g * sig n y) := by
          field_simp; ring
        rw [h2]; field_simp
      rw [this, one_smul]
  · rintro _ ⟨x, hx, rfl⟩
    have hb := bC_subset_box hn hx
    have h0 := sig_nonneg hb
    have h1 := hb.2
    refine ⟨(n * (1 + g) / (1 + n * g))⁻¹ • (psi n g hg).app x, ⟨_, ?_, idP_app _⟩, ?_⟩
    · rw [bD_eq_box, psi_app]
      refine ⟨fun i => ?_, ?_⟩
      · have := hb.1 i
        simp only [PiLp.smul_apply, smul_eq_mul]; positivity
      · rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_le_iff₀ hl, mul_one,
          div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + g)]
    · simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_smul,
        mul_inv_cancel₀ hl.ne', one_smul]

lemma projDist_eq_one (hn : 1 ≤ n) : projDist (bC n) (bD n) = 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hbdd : BddBelow {lam : ℝ | ∃ (Φ Ψ : ProjTrans n) (p : E n),
        Witness (bC n) (bD n) Φ Ψ p lam} :=
      ⟨1, by rintro lam ⟨Φ, Ψ, p, h⟩; exact one_le_of_witness hn (bD_interior hn) h⟩
    refine (csInf_le hbdd ⟨_, _, _, witness_psi hn (1 / ε) (by positivity)⟩).trans ?_
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos hε hε]
  · refine le_csInf ⟨_, ⟨_, _, _, witness_psi hn 1 one_pos⟩⟩ ?_
    rintro lam ⟨Φ, Ψ, p, h⟩
    exact one_le_of_witness hn (bD_interior hn) h

/-- In every dimension `n ≥ 2` there are convex bodies `C`, `D` with `d_π(C, D) = 1` for which the
infimum in (82) is not attained. -/
theorem not_attained (hn : 2 ≤ n) : ∃ C D : ConvexBody (E n),
    (interior (C : Set (E n))).Nonempty ∧ (interior (D : Set (E n))).Nonempty ∧ projDist C D = 1 ∧
      ¬ ∃ (Φ Ψ : ProjTrans n) (p : E n), Witness C D Φ Ψ p (projDist C D) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨bC n, bD n, (bD_interior hn1).mono (interior_mono bD_subset_bC), bD_interior hn1,
    projDist_eq_one hn1, ?_⟩
  rintro ⟨Φ, Ψ, p, h⟩
  rw [projDist_eq_one hn1] at h
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  have he : Φ.app '' (bD n : Set (E n)) = Ψ.app '' (bC n : Set (E n)) := by
    apply Subset.antisymm h3
    simpa using h4
  have h5 := encard_extreme_le Φ Ψ (bC n).convex (bD n).convex h1 h2 he
  rw [extreme_bC hn, encard_vC hn] at h5
  have h6 : ((bD n : Set (E n)).extremePoints ℝ).encard ≤ (vD n).encard :=
    encard_le_encard extremePoints_convexHull_subset
  have h7 : (vD n).encard ≠ ⊤ := vD_finite.encard_lt_top.ne
  exact absurd (h5.trans h6) (not_le.2 ((ENat.lt_add_one_iff h7).2 le_rfl))

/-- The answer to Problem 44 is negative. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨C, D, hC, hD, -, hne⟩ := not_attained (n := 2) le_rfl
  exact hne (h 2 (by norm_num) C D hC hD)

end Swarm
