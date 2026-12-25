import Mathlib

namespace Swarm

open MeasureTheory Set

/-- The space `ℝⁿ` (with Lebesgue measure). -/
abbrev E (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- An `n`-dimensional simplex: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex (T : Set (E n)) : Prop :=
  ∃ v : Fin (n + 1) → E n, AffineIndependent ℝ v ∧ T = convexHull ℝ (range v)

/-- The cube `[-1,1]ⁿ`. -/
def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1}

/-- The standard cross-polytope, i.e. the unit ball of `ℓ₁ⁿ`. -/
def crossPolytope (n : ℕ) : Set (E n) := {x | ∑ i, |x i| ≤ 1}

/-- A parallelotope: an affine image of the cube. -/
def IsParallelotope (M : Set (E n)) : Prop := ∃ a : E n ≃ᵃ[ℝ] E n, M = a '' cube n

/-- An `n`-dimensional cross-polytope: an affine image of the standard one. -/
def IsCrossPolytope (M : Set (E n)) : Prop := ∃ a : E n ≃ᵃ[ℝ] E n, M = a '' crossPolytope n

/-- `c` is a centre of symmetry of `M`. -/
def IsCenter (c : E n) (M : Set (E n)) : Prop := ∀ x ∈ M, (2 : ℝ) • c - x ∈ M

/-- The centroid (centre of mass) of `K`: the average of `x` over `K`. -/
noncomputable def cen (K : Set (E n)) : E n := ⨍ x in K, x

/-- The centered Banach-Mazur distance `d^ctr_BM(C, M)` (Definition 5 of the paper): the infimum of
the `lam > 0` for which there are an affine transformation `a` and a homothety `h` with ratio `lam`
centred at the centre `c` of `M` such that `M ⊆ a(C) ⊆ h(M)`. -/
noncomputable def dctr (C M : Set (E n)) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n), IsCenter c M ∧
    M ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety c lam '' M}

/-- The centroid Banach-Mazur distance `d^cen_BM(C, D)` (Definition 6 of the paper): the infimum of
the `lam > 0` for which there are an affine transformation `a` and a homothety `h` with ratio `lam`
such that `C ⊆ a(D) ⊆ h(C)` and `cen(C) = cen(a(D)) = cen(h(C))`. -/
noncomputable def dcen (C D : Set (E n)) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n),
    C ⊆ a '' D ∧ a '' D ⊆ AffineMap.homothety c lam '' C ∧
    cen C = cen (a '' D) ∧ cen (a '' D) = cen (AffineMap.homothety c lam '' C)}

/-- `m` is a Hadamard number: there is an `m × m` matrix with entries `±1` and pairwise orthogonal
rows. -/
def HadamardNumber (m : ℕ) : Prop :=
  ∃ H : Matrix (Fin m) (Fin m) ℝ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

/-- An answer to Problem 38 of arXiv:2611.21947 (estimate `d^ctr_BM(T, M)` and `d^cen_BM(T, M)`, for
`T` a simplex and `M` a parallelotope or a cross-polytope, in the dimensions `n` for which `n + 1`
is not a Hadamard number, using the ubiquity of Hadamard numbers).

For every `n ≥ 1`, every `n`-simplex `T` and every parallelotope or cross-polytope `M`:
* `n ≤ d^ctr(T, M) ≤ d^cen(T, M) < n + 1`;
* `d^cen(T, M) ≤ n + (2 - (n + 1) / h)` for every Hadamard number `h` with `(n + 1)/2 ≤ h < n + 1`
  (so the estimate is the better, the closer `h` is to `(n + 1)/2`);
* both are equal to `n` if `n + 1` is a Hadamard number (Theorem 28 of the paper);
and, uniformly in `T` and `M`, both distances are `n + o(1)` as `n → ∞`, through all `n`. -/
def Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ T M : Set (E n), IsSimplex T → (IsParallelotope M ∨ IsCrossPolytope M) →
    (n : ℝ) ≤ dctr T M ∧ dctr T M ≤ dcen T M ∧ dcen T M < n + 1 ∧
    (∀ h : ℕ, HadamardNumber h → h < n + 1 → n + 1 ≤ 2 * h →
      dcen T M ≤ n + (2 - ((n : ℝ) + 1) / h)) ∧
    (HadamardNumber (n + 1) → dctr T M = n ∧ dcen T M = n)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T M : Set (E n), IsSimplex T →
    (IsParallelotope M ∨ IsCrossPolytope M) →
    (n : ℝ) ≤ dctr T M ∧ dctr T M ≤ dcen T M ∧ dcen T M ≤ n + ε

/-! ### Centroids and affine maps -/

/-- Bodies for which the centroid behaves well. -/
def Good (K : Set (E n)) : Prop := IsCompact K ∧ (interior K).Nonempty

lemma Good.image {K : Set (E n)} (hK : Good K) (g : E n ≃ᵃ[ℝ] E n) : Good (g '' K) := by
  have hc : Continuous g := g.toAffineMap.continuous_of_finiteDimensional
  have hc' : Continuous g.symm := g.symm.toAffineMap.continuous_of_finiteDimensional
  refine ⟨hK.1.image hc, ?_⟩
  let φ : E n ≃ₜ E n := ⟨g.toEquiv, hc, hc'⟩
  have : interior (g '' K) = g '' interior K := (φ.image_interior K).symm
  rw [this]
  exact hK.2.image _

lemma cen_image {K : Set (E n)} (hK : Good K) (g : E n ≃ᵃ[ℝ] E n) : cen (g '' K) = g (cen K) := by
  have hm : MeasurableSet K := hK.1.isClosed.measurableSet
  have hfin : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  have hpos : 0 < volume.real K :=
    ENNReal.toReal_pos ((Measure.measure_pos_of_nonempty_interior _ hK.2).ne') hfin
  let A : E n →L[ℝ] E n := LinearMap.toContinuousLinearMap (g.linear : E n →ₗ[ℝ] E n)
  have hA : ∀ x, g x = A x + g 0 := by
    intro x
    have := g.map_vadd 0 x
    simpa [A] using this
  have hd : ∀ x ∈ K, HasFDerivWithinAt (g : E n → E n) A K x := by
    intro x _
    have : (g : E n → E n) = fun x => A x + g 0 := funext hA
    rw [this]
    exact (A.hasFDerivAt.add_const _).hasFDerivWithinAt
  have hinj : InjOn (g : E n → E n) K := g.injective.injOn
  have hdet : 0 < |A.det| := by
    rw [abs_pos]
    have h1 : LinearMap.det (g.linear : E n →ₗ[ℝ] E n) ≠ 0 := (LinearEquiv.isUnit_det' g.linear).ne_zero
    exact h1
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hinj (fun _ => (1 : ℝ))
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hinj (fun x => x)
  have hv : volume.real (g '' K) = |A.det| * volume.real K := by
    simpa [mul_comm] using h1
  have hint : IntegrableOn (fun x : E n => x) K := continuous_id.continuousOn.integrableOn_compact hK.1
  have h3 : ∫ x in K, g x = A (∫ x in K, x) + volume.real K • g 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hA),
      integral_add (A.integrable_comp hint) (integrableOn_const hfin), A.integral_comp_comm hint]
    simp
  unfold cen
  rw [setAverage_eq, setAverage_eq, hv, h2, integral_smul, h3, hA ((volume.real K)⁻¹ • _), map_smul,
    smul_smul, smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp
  · rw [show (|A.det| * volume.real K)⁻¹ * |A.det| * volume.real K = 1 by field_simp, one_smul]

/-- Point reflection. -/
noncomputable def refl (c : E n) : E n ≃ᵃ[ℝ] E n := AffineEquiv.pointReflection ℝ c

lemma refl_apply (c x : E n) : refl c x = (2 : ℝ) • c - x := by
  change (c - x) + c = _
  rw [two_smul]; abel

lemma cen_eq_of_center {K : Set (E n)} (hK : Good K) {c : E n} (hc : IsCenter c K) : cen K = c := by
  have h : refl c '' K = K := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [refl_apply]; exact hc x hx
    · intro x hx
      refine ⟨_, hc x hx, ?_⟩
      rw [refl_apply]; abel
  have h1 := cen_image hK (refl c)
  rw [h, refl_apply] at h1
  have h2 : (2 : ℝ) • cen K = (2 : ℝ) • c := by
    nth_rw 1 [two_smul]
    nth_rw 1 [h1]
    abel
  exact smul_right_injective _ (two_ne_zero' ℝ) h2

lemma IsCenter.image {K : Set (E n)} {c : E n} (hc : IsCenter c K) (g : E n ≃ᵃ[ℝ] E n) :
    IsCenter (g c) (g '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, hc x hx, ?_⟩
  have h : ∀ x, g x = g.linear x + g 0 := by
    intro x
    simpa using g.map_vadd 0 x
  rw [h, h c, h x, map_sub, map_smul]
  simp only [two_smul]
  abel

/-! ### Affine bases and simplices -/

/-- The affine basis given by the vertices of a simplex. -/
lemma exists_basis {v : Fin (n + 1) → E n} (hv : AffineIndependent ℝ v) :
    ∃ b : AffineBasis (Fin (n + 1)) ℝ (E n), ⇑b = v :=
  ⟨⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩, rfl⟩

lemma expand (b : AffineBasis (Fin (n + 1)) ℝ (E n)) (f : E n →ᵃ[ℝ] ℝ) (x : E n) :
    f x = ∑ j, b.coord j x * f (b j) := by
  conv_lhs => rw [← b.affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one x),
    Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)]
  simp

lemma exists_equiv (b b' : AffineBasis (Fin (n + 1)) ℝ (E n)) :
    ∃ e : E n ≃ᵃ[ℝ] E n, ∀ j, e (b j) = b' j := by
  let L : E n ≃ₗ[ℝ] E n := (b.basisOf 0).equiv (b'.basisOf 0) (Equiv.refl _)
  refine ⟨((AffineEquiv.vaddConst ℝ (b 0)).symm.trans L.toAffineEquiv).trans
    (AffineEquiv.vaddConst ℝ (b' 0)), fun j => ?_⟩
  by_cases hj : j = 0
  · subst hj; simp
  · have h : L (b j - b 0) = b' j - b' 0 := by
      have := (b.basisOf 0).equiv_apply ⟨j, hj⟩ (b'.basisOf 0) (Equiv.refl _)
      simpa [L, AffineBasis.basisOf_apply] using this
    simp [h]

lemma image_hull (g : E n ≃ᵃ[ℝ] E n) (v : Fin (n + 1) → E n) :
    g '' convexHull ℝ (range v) = convexHull ℝ (range fun j => g (v j)) := by
  have := (g : E n →ᵃ[ℝ] E n).image_convexHull (range v)
  rw [← range_comp] at this
  exact this

lemma IsSimplex.image {T : Set (E n)} (hT : IsSimplex T) (g : E n ≃ᵃ[ℝ] E n) :
    IsSimplex (g '' T) := by
  obtain ⟨v, hv, rfl⟩ := hT
  exact ⟨fun j => g (v j), hv.map' g.toAffineMap g.injective, image_hull g v⟩

lemma IsSimplex.good {T : Set (E n)} (hT : IsSimplex T) : Good T := by
  obtain ⟨v, hv, rfl⟩ := hT
  refine ⟨(finite_range v).isCompact_convexHull ℝ, ?_⟩
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  exact hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)

lemma cen_simplex {v : Fin (n + 1) → E n} (hv : AffineIndependent ℝ v) (h0 : ∑ j, v j = 0) :
    cen (convexHull ℝ (range v)) = 0 := by
  have hG : Good (convexHull ℝ (range v)) := IsSimplex.good ⟨v, hv, rfl⟩
  obtain ⟨b, rfl⟩ := exists_basis hv
  set c := cen (convexHull ℝ (range b)) with hc
  have hsym : ∀ i, b.coord i c = b.coord 0 c := by
    intro i
    let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i
    obtain ⟨e, he⟩ := exists_equiv b (b.reindex σ.symm)
    have he' : ∀ j, e (b j) = b (σ j) := by intro j; rw [he]; simp
    have h1 : e '' convexHull ℝ (range b) = convexHull ℝ (range b) := by
      rw [image_hull]
      congr 1
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨σ j, (he' j).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨σ.symm j, by simp [he']⟩
    have h2 := cen_image hG e
    rw [h1, ← hc] at h2
    have h3 := expand b ((b.coord i).comp (e : E n →ᵃ[ℝ] E n)) c
    simp only [AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, he', ← h2, b.coord_apply] at h3
    rw [h3, Finset.sum_eq_single 0]
    · simp [σ]
    · intro j _ hj
      have : i ≠ σ j := by
        intro h
        apply hj
        apply σ.injective
        rw [← h]; simp [σ]
      simp [this]
    · simp
  have h4 := b.linear_combination_coord_eq_self c
  simp only [hsym, ← Finset.smul_sum, h0, smul_zero] at h4
  exact h4.symm

/-! ### The lower bound -/

lemma homothety_image (g : E n ≃ᵃ[ℝ] E n) (c x : E n) (r : ℝ) :
    g (AffineMap.homothety c r x) = AffineMap.homothety (g c) r (g x) := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap]
  exact g.apply_lineMap c x r

lemma lower {T K : Set (E n)} (hT : IsSimplex T) {p c : E n} (hp : IsCenter p K) {lam : ℝ}
    (hl : 0 < lam) (h1 : T ⊆ K) (h2 : K ⊆ AffineMap.homothety c lam '' T) : (n : ℝ) ≤ lam := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨b, rfl⟩ := exists_basis hv
  have hpos : ∀ i, ∀ x ∈ convexHull ℝ (range b), 0 ≤ b.coord i x := by
    intro i x hx
    rw [b.convexHull_eq_nonneg_coord] at hx
    exact hx i
  have key : ∀ i, (1 - lam) * b.coord i c ≤ 2 * b.coord i p - 1 := by
    intro i
    obtain ⟨t, ht, hte⟩ := h2 (hp _ (h1 (subset_convexHull ℝ _ (mem_range_self i))))
    have h3 : b.coord i ((2 : ℝ) • p - b i) = 2 * b.coord i p - 1 := by
      have h := (b.coord i).apply_lineMap (b i) p 2
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, b.coord_apply_eq] at h
      have h' : (2 : ℝ) • (p -ᵥ b i) +ᵥ b i = (2 : ℝ) • p - b i := by
        simp only [vsub_eq_sub, vadd_eq_add, smul_sub, two_smul]; abel
      rw [h'] at h
      rw [h]; simp; ring
    have h4 : b.coord i (AffineMap.homothety c lam t) = lam * b.coord i t + (1 - lam) * b.coord i c := by
      rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply]
      simp; ring
    rw [hte, h3] at h4
    nlinarith [mul_nonneg hl.le (hpos i t ht)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [← Finset.mul_sum, b.sum_coord_apply_eq_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    b.sum_coord_apply_eq_one] at hsum
  simp at hsum
  linarith

lemma homothety_equiv (c : E n) {lam : ℝ} (hl : lam ≠ 0) :
    ∃ e : E n ≃ᵃ[ℝ] E n, ∀ x, e x = AffineMap.homothety c lam x :=
  ⟨AffineEquiv.homothetyUnitsMulHom c (Units.mk0 lam hl), fun x => rfl⟩

/-- The admissible ratios for `dctr`. -/
def Sctr (C M : Set (E n)) : Set ℝ := {lam : ℝ | 0 < lam ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n),
    IsCenter c M ∧ M ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety c lam '' M}

/-- The admissible ratios for `dcen`. -/
def Scen (C D : Set (E n)) : Set ℝ := {lam : ℝ | 0 < lam ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n),
    C ⊆ a '' D ∧ a '' D ⊆ AffineMap.homothety c lam '' C ∧
    cen C = cen (a '' D) ∧ cen (a '' D) = cen (AffineMap.homothety c lam '' C)}

lemma lower_ctr {T M : Set (E n)} (hT : IsSimplex T) {lam : ℝ} (h : lam ∈ Sctr T M) :
    (n : ℝ) ≤ lam := by
  obtain ⟨hl, a, c, hc, h1, h2⟩ := h
  obtain ⟨e, he⟩ := homothety_equiv c hl.ne'
  have hee : (AffineMap.homothety c lam : E n → E n) = e := (funext he).symm
  refine lower (hT.image a) (K := AffineMap.homothety c lam '' M) (p := c) (c := c) ?_ hl h2
    (image_mono h1)
  rw [hee]
  have := hc.image e
  rwa [he, AffineMap.homothety_apply_same] at this

lemma cen_sub_ctr {T M : Set (E n)} (hT : IsSimplex T) (hM : Good M) {p : E n}
    (hp : IsCenter p M) : Scen T M ⊆ Sctr T M := by
  rintro lam ⟨hl, a, c, h1, h2, h3, h4⟩
  obtain ⟨e, he⟩ := homothety_equiv c hl.ne'
  have hee : (AffineMap.homothety c lam : E n → E n) = e := (funext he).symm
  have h5 : cen (a '' M) = a p := cen_eq_of_center (hM.image a) (hp.image a)
  have hq : cen T = a p := h3.trans h5
  have h6 : AffineMap.homothety c lam (a p) = a p := by
    rw [hee, cen_image hT.good, hq, h5] at h4
    rw [hee]; exact h4.symm
  have h7 : ∀ x, AffineMap.homothety c lam x = AffineMap.homothety (a p) lam x := by
    intro x
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at h6 ⊢
    have : lam • (x - c) + c = lam • (x - a p) + (lam • (a p - c) + c) := by
      simp only [smul_sub]; abel
    rw [this, h6]
  refine ⟨hl, e.trans a.symm, p, hp, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hte⟩ := h2 ⟨x, hx, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [AffineEquiv.trans_apply, he, hte]; simp
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨m, hm, rfl⟩ := h1 ht
    refine ⟨m, hm, ?_⟩
    rw [AffineEquiv.trans_apply, he, h7, ← homothety_image]
    simp

/-! ### The upper bound from a centred configuration -/

lemma mem_Scen {T M K : Set (E n)} (hT : IsSimplex T) (hKg : Good K) (hK0 : IsCenter 0 K)
    (hKc : Convex ℝ K) (hM : ∃ a : E n ≃ᵃ[ℝ] E n, M = a '' K) {mu : ℝ} (hmu : 0 < mu)
    {V : Fin (n + 1) → E n} (hV : AffineIndependent ℝ V) (hV0 : ∑ j, V j = 0) (hVK : ∀ j, V j ∈ K)
    (hsub : ∀ x ∈ K, mu⁻¹ • x ∈ convexHull ℝ (range V)) : mu ∈ Scen T M := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨a, rfl⟩ := hM
  obtain ⟨b, hb⟩ := exists_basis hv
  obtain ⟨B, hB⟩ := exists_basis hV
  obtain ⟨g, hg⟩ := exists_equiv B b
  have hgS : g '' convexHull ℝ (range V) = convexHull ℝ (range v) := by
    rw [image_hull, ← hB, ← hb]; simp only [hg]
  have hSg : Good (convexHull ℝ (range V)) := IsSimplex.good ⟨V, hV, rfl⟩
  have haM : (a.symm.trans g) '' (a '' K) = g '' K := by
    rw [image_image]; simp
  have hcT : cen (convexHull ℝ (range v)) = g 0 := by
    rw [← hgS, cen_image hSg, cen_simplex hV hV0]
  have hcM : cen (g '' K) = g 0 := cen_eq_of_center (hKg.image g) (hK0.image g)
  obtain ⟨e, he⟩ := homothety_equiv (g 0) hmu.ne'
  have hee : (AffineMap.homothety (g 0) mu : E n → E n) = e := (funext he).symm
  refine ⟨hmu, a.symm.trans g, g 0, ?_, ?_, ?_, ?_⟩
  · rw [haM, ← hgS]
    exact image_mono (convexHull_min (by rintro _ ⟨j, rfl⟩; exact hVK j) hKc)
  · rw [haM, ← hgS]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, hsub x hx, rfl⟩, ?_⟩
    rw [← homothety_image]
    congr 1
    simp [AffineMap.homothety_apply, smul_smul, hmu.ne']
  · rw [haM, hcT, hcM]
  · rw [haM, hcM, hee, cen_image (IsSimplex.good ⟨v, hv, rfl⟩), hcT, he,
      AffineMap.homothety_apply_same]

/-- Combinatorial data for a simplex with centroid `0` inside the cube, whose dilate by `mu`
contains the cube: the vertices `V j` and the linear parts `L j` of the barycentric coordinates. -/
def Cfg (n : ℕ) (mu : ℝ) : Prop :=
  ∃ V L : Fin (n + 1) → Fin n → ℝ, (∀ k, ∑ j, V j k = 0) ∧ (∀ k, ∑ j, L j k = 0) ∧
    (∀ k k', ∑ j, V j k * L j k' = if k = k' then 1 else 0) ∧ (∀ j k, |V j k| ≤ 1) ∧
    ∀ j, ((n : ℝ) + 1) * ∑ k, |L j k| ≤ mu

lemma repr {V L : Fin (n + 1) → Fin n → ℝ}
    (h3 : ∀ k k', ∑ j, V j k * L j k' = if k = k' then 1 else 0) (x : E n) :
    ∑ j, (∑ k, L j k * x k) • V j = x := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ k', ∑ j, L j k' * x k' * V j k = (if k = k' then 1 else 0) * x k' := by
    intro k'
    rw [← h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [this]

lemma cfg_mem {T M K : Set (E n)} (hT : IsSimplex T) (hKg : Good K) (hK0 : IsCenter 0 K)
    (hKc : Convex ℝ K) (hM : ∃ a : E n ≃ᵃ[ℝ] E n, M = a '' K) {mu : ℝ} (hmu : 0 < mu)
    {V L : Fin (n + 1) → Fin n → ℝ} (h1 : ∀ k, ∑ j, V j k = 0) (h2 : ∀ k, ∑ j, L j k = 0)
    (h3 : ∀ k k', ∑ j, V j k * L j k' = if k = k' then 1 else 0) (hVK : ∀ j, V j ∈ K)
    (h5 : ∀ x ∈ K, ∀ j, -mu ≤ ((n : ℝ) + 1) * ∑ k, L j k * x k) : mu ∈ Scen T M := by
  have hV0 : ∑ j, V j = 0 := by ext k; simpa using h1 k
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmem : ∀ x, (∀ j, 0 ≤ 1 / ((n : ℝ) + 1) + ∑ k, L j k * x k) →
      x ∈ convexHull ℝ (range V) := by
    intro x hx
    have hs : ∑ j, (1 / ((n : ℝ) + 1) + ∑ k, L j k * x k) = 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j k => L j k * x k)]
      simp only [← Finset.sum_mul, h2]
      simp; field_simp
    have hr : ∑ j, (1 / ((n : ℝ) + 1) + ∑ k, L j k * x k) • V j = x := by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← Finset.smul_sum, hV0, repr h3]; simp
    rw [← hr]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hx j) hs
      fun j _ => subset_convexHull ℝ _ (mem_range_self j)
  have hspan : vectorSpan ℝ (range V) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j, (∑ k, L j k * x k) • (V j -ᵥ V 0) := by
      conv_lhs => rw [← repr h3 x]
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [Finset.sum_comm (f := fun j k => L j k * x k)]
      simp only [← Finset.sum_mul, h2]
      simp
    rw [hx]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self 0))
  have hV : AffineIndependent ℝ V := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ V (n := n) (by simp), hspan]
    simp
  refine mem_Scen hT hKg hK0 hKc hM hmu hV hV0 hVK fun x hx => hmem _ fun j => ?_
  have h6 := h5 x hx j
  have h7 : ∑ k, L j k * (mu⁻¹ • x) k = mu⁻¹ * ∑ k, L j k * x k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  rw [h7]
  have h8 : 1 / ((n : ℝ) + 1) + mu⁻¹ * ∑ k, L j k * x k =
      (mu + ((n : ℝ) + 1) * ∑ k, L j k * x k) / (mu * ((n : ℝ) + 1)) := by
    field_simp
  rw [h8]
  apply div_nonneg <;> [linarith; positivity]

lemma ball_good {K : Set (E n)} (hc : IsClosed K) (hb : ∀ x ∈ K, ∀ i, |x i| ≤ 1)
    (h0 : ∃ ε > 0, ∀ x : E n, (∀ i, |x i| ≤ ε) → x ∈ K) : Good K := by
  constructor
  · refine Metric.isCompact_of_isClosed_isBounded hc ?_
    refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hb x hx
  · obtain ⟨ε, he, h⟩ := h0
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 ε, fun x hx => h x fun i => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self he⟩⟩
    rw [mem_ball_zero_iff] at hx
    exact (norm_le_pi_norm x i).trans hx.le

lemma cube_good : Good (cube n) := by
  refine ball_good ?_ (fun _ hx => hx) ⟨1, one_pos, fun x hx => hx⟩
  have : cube n = ⋂ i, {x : E n | |x i| ≤ 1} := by ext x; simp [cube]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma cross_good : Good (crossPolytope n) := by
  refine ball_good (isClosed_le (by fun_prop) continuous_const) (fun x hx i => ?_)
    ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx => ?_⟩
  · exact (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hx
  · refine (Finset.sum_le_sum fun i _ => hx i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_le_one (by positivity)]; linarith

lemma cube_center : IsCenter (0 : E n) (cube n) := by
  intro x hx i; simpa using hx i

lemma cross_center : IsCenter (0 : E n) (crossPolytope n) := by
  intro x hx
  simpa [crossPolytope] using hx

lemma cube_convex : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx i; exact hy i]
    _ = 1 := by linarith

lemma cross_convex : Convex ℝ (crossPolytope n) := by
  intro x hx y hy a b ha hb hab
  calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |(a • x + b • y) i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx; exact hy]
    _ = 1 := by linarith

lemma scen_of_cfg {T M : Set (E n)} (hT : IsSimplex T) (hM : IsParallelotope M ∨ IsCrossPolytope M)
    {mu : ℝ} (hmu : 0 < mu) (h : Cfg n mu) : mu ∈ Scen T M := by
  obtain ⟨V, L, h1, h2, h3, h4, h5⟩ := h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hM with hM | hM
  · refine cfg_mem hT cube_good cube_center cube_convex hM hmu h1 h2 h3 h4 fun x hx j => ?_
    have h6 : |∑ k, L j k * x k| ≤ ∑ k, |L j k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx k)
    have h7 := (abs_le.1 h6).1
    nlinarith [h5 j]
  · refine cfg_mem hT cross_good cross_center cross_convex hM hmu
      (V := fun j k => -(((n : ℝ) + 1) / mu) * L j k) (L := fun j k => -(mu / ((n : ℝ) + 1)) * V j k)
      (fun k => ?_) (fun k => ?_) (fun k k' => ?_) (fun j => ?_) fun x hx j => ?_
    · rw [← Finset.mul_sum, h2, mul_zero]
    · rw [← Finset.mul_sum, h1, mul_zero]
    · have : ∀ j, -(((n : ℝ) + 1) / mu) * L j k * (-(mu / ((n : ℝ) + 1)) * V j k') =
          V j k' * L j k := by intro j; field_simp
      simp only [this, h3, eq_comm]
    · change ∑ k, |-(((n : ℝ) + 1) / mu) * L j k| ≤ 1
      simp only [abs_mul, abs_neg, abs_of_pos (div_pos hn hmu)]
      rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_one hmu]
      exact h5 j
    · have h6 : |∑ k, V j k * x k| ≤ 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_) hx)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (h4 j k)
      have h7 : ((n : ℝ) + 1) * ∑ k, -(mu / ((n : ℝ) + 1)) * V j k * x k =
          -(mu * ∑ k, V j k * x k) := by
        simp only [mul_assoc]
        rw [← Finset.mul_sum]; field_simp
      rw [h7]
      nlinarith [(abs_le.1 h6).2]

/-! ### Hadamard matrices -/

/-- A Hadamard number as a statement about a normalised matrix with both orthogonality relations. -/
lemma HadamardNumber.normal {m : ℕ} (hm : HadamardNumber (m + 1)) :
    ∃ H : Fin (m + 1) → Fin (m + 1) → ℝ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧ (∀ i, H i 0 = 1) ∧
      (∀ i j, ∑ k, H i k * H j k = if i = j then (m : ℝ) + 1 else 0) ∧
      (∀ i j, ∑ k, H k i * H k j = if i = j then (m : ℝ) + 1 else 0) := by
  obtain ⟨H, h1, h2⟩ := hm
  have hsq : ∀ i j, H i j * H i j = 1 := by
    intro i j; rcases h1 i j with h | h <;> rw [h] <;> norm_num
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j => H i 0 * H i j
  have g1 : ∀ i j, ∑ k, G i k * G j k = if i = j then (m : ℝ) + 1 else 0 := by
    intro i j
    have : ∀ k, G i k * G j k = (H i 0 * H j 0) * (H i k * H j k) := fun k => by
      simp only [G]; ring
    simp only [this, ← Finset.mul_sum]
    split_ifs with hij
    · subst hij; simp [hsq]
    · rw [h2 i j hij, mul_zero]
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have g2 : G * (((m : ℝ) + 1)⁻¹ • G.transpose) = 1 := by
    ext i j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, g1, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [hm0]
  have g3 := mul_eq_one_comm.1 g2
  refine ⟨G, fun i j => ?_, fun i => hsq i 0, g1, fun i j => ?_⟩
  · simp only [G]
    rcases h1 i 0 with h | h <;> rcases h1 i j with h' | h' <;> rw [h, h'] <;> norm_num
  · have := congrFun (congrFun g3 i) j
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply] at this
    simp only [Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [inv_mul_eq_iff_eq_mul₀ hm0] at this
    rw [this]; split_ifs <;> simp

/-- `Cfg` can be checked on arbitrary index types. -/
lemma cfg_of_types {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ] {mu : ℝ}
    (hκ : Fintype.card κ = n + 1) (hγ : Fintype.card γ = n) (V L : κ → γ → ℝ)
    (h1 : ∀ k, ∑ j, V j k = 0) (h2 : ∀ k, ∑ j, L j k = 0)
    (h3 : ∀ k k', ∑ j, V j k * L j k' = if k = k' then 1 else 0) (h4 : ∀ j k, |V j k| ≤ 1)
    (h5 : ∀ j, ((n : ℝ) + 1) * ∑ k, |L j k| ≤ mu) : Cfg n mu := by
  let e : Fin (n + 1) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  let f : Fin n ≃ γ := (Fintype.equivFinOfCardEq hγ).symm
  refine ⟨fun j k => V (e j) (f k), fun j k => L (e j) (f k), fun k => ?_, fun k => ?_,
    fun k k' => ?_, fun j k => h4 _ _, fun j => ?_⟩
  · rw [e.sum_comp fun j => V j (f k)]; exact h1 _
  · rw [e.sum_comp fun j => L j (f k)]; exact h2 _
  · rw [e.sum_comp fun j => V j (f k) * L j (f k'), h3]; simp
  · rw [f.sum_comp fun k => |L (e j) k|]; exact h5 _

/-- The regular simplex given by a Hadamard matrix of order `n + 1`. -/
lemma cfg_hadamard (h : HadamardNumber (n + 1)) : Cfg n n := by
  obtain ⟨H, h1, h0, -, h3⟩ := h.normal
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hz : ∀ k : Fin n, ∑ j, H j k.succ = 0 := by
    intro k
    have := h3 k.succ 0
    simpa [h0, Fin.succ_ne_zero] using this
  have ha : ∀ i j, |H i j| = 1 := by
    intro i j; rcases h1 i j with h | h <;> rw [h] <;> norm_num
  refine ⟨fun j k => H j k.succ, fun j k => H j k.succ / ((n : ℝ) + 1), hz, fun k => ?_,
    fun k k' => ?_, fun j k => (ha _ _).le, fun j => ?_⟩
  · rw [← Finset.sum_div, hz, zero_div]
  · simp only [← mul_div_assoc]
    rw [← Finset.sum_div, h3]
    simp only [Fin.succ_inj]
    split_ifs <;> simp [hn]
  · simp only [abs_div, ha, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    simp; field_simp; rfl

/-- The cluster simplex: one cluster of `h` vertices (a regular simplex from a Hadamard matrix of
order `h`), and `r` small clusters of one or two vertices, positioned with a Hadamard matrix of
order `r`. Here `h = p + 1`, `r = q + 1`, and `s` of the small clusters have two vertices. -/
lemma cfg_cluster {p q s : ℕ} (hp : HadamardNumber (p + 1)) (hq : HadamardNumber (q + 1))
    (hs : s ≤ q + 1) (hn : p + 1 + (q + 1) + s = n + 1) (hle : q + 1 + s ≤ p + 1) :
    Cfg n (n + (2 - ((n : ℝ) + 1) / ((p + 1 : ℕ) : ℝ))) := by
  obtain ⟨H, H1, H0, -, H3⟩ := hp.normal
  obtain ⟨Z, Z1, Z0, Z2, Z3⟩ := hq.normal
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hP : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hQ : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hnR : (p : ℝ) + 1 + (q + 1) + s = n + 1 := by exact_mod_cast hn
  have hleR : (q : ℝ) + 1 + s ≤ p + 1 := by exact_mod_cast hle
  have hsR : (s : ℝ) ≤ q + 1 := by exact_mod_cast hs
  have aH : ∀ i j, |H i j| = 1 := by
    intro i j; rcases H1 i j with h | h <;> rw [h] <;> norm_num
  have aZ : ∀ i j, |Z i j| = 1 := by
    intro i j; rcases Z1 i j with h | h <;> rw [h] <;> norm_num
  have Hz : ∀ k : Fin p, ∑ j, H j k.succ = 0 := by
    intro k
    have := H3 k.succ 0
    simpa [H0, Fin.succ_ne_zero] using this
  let f : Fin s → Fin (q + 1) := Fin.castLE hs
  have hf : ∀ t t', f t = f t' ↔ t = t' := fun t t' => (Fin.castLE_injective hs).eq_iff
  -- the sizes of the small clusters
  let w : Fin (q + 1) → ℝ := fun i => 1 + ∑ t, if i = f t then 1 else 0
  have w2 : ∀ t, w (f t) = 2 := by
    intro t; simp only [w, hf]; simp; norm_num
  have w1 : ∀ i, (∀ t, i ≠ f t) → w i = 1 := by
    intro i hi; simp [w, hi]
  have w12 : ∀ i, w i = 1 ∨ w i = 2 := by
    intro i
    by_cases h : ∃ t, i = f t
    · obtain ⟨t, rfl⟩ := h; exact Or.inr (w2 t)
    · push Not at h; exact Or.inl (w1 i h)
  have wpos : ∀ i, 0 < w i := by intro i; rcases w12 i with h | h <;> rw [h] <;> norm_num
  have hw : ∀ F : Fin (q + 1) → ℝ, ∑ i, F i + ∑ t, F (f t) = ∑ i, w i * F i := by
    intro F
    simp only [w, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    simp
  -- normalised first coordinates
  let d : Fin (q + 1) → ℝ := fun k => if k = 0 then 1 / ((n : ℝ) + 1) else 0
  let S : Fin (q + 1) → ℝ := fun k => ∑ i, Z i k + ∑ t, Z (f t) k
  let l : Fin (q + 1) → Fin (q + 1) → ℝ := fun i k => Z i k / (((q : ℝ) + 1) * w i) - d k
  let V : (Fin (p + 1) ⊕ Fin (q + 1) ⊕ Fin s) → (Fin p ⊕ Fin (q + 1) ⊕ Fin s) → ℝ :=
    Sum.elim (fun j => Sum.elim (fun k => H j k.succ)
        (Sum.elim (fun k => -(S k / ((p : ℝ) + 1))) fun _ => 0))
      (Sum.elim (fun i => Sum.elim (fun _ => 0) (Sum.elim (fun k => Z i k)
          fun t => if i = f t then 1 else 0))
        fun u => Sum.elim (fun _ => 0) (Sum.elim (fun k => Z (f u) k)
          fun t => if u = t then -1 else 0))
  let L : (Fin (p + 1) ⊕ Fin (q + 1) ⊕ Fin s) → (Fin p ⊕ Fin (q + 1) ⊕ Fin s) → ℝ :=
    Sum.elim (fun j => Sum.elim (fun k => H j k.succ / ((p : ℝ) + 1))
        (Sum.elim (fun k => -d k) fun _ => 0))
      (Sum.elim (fun i => Sum.elim (fun _ => 0) (Sum.elim (fun k => l i k)
          fun t => if i = f t then 1 / 2 else 0))
        fun u => Sum.elim (fun _ => 0) (Sum.elim (fun k => l (f u) k)
          fun t => if u = t then -1 / 2 else 0))
  have Zcol : ∀ k, ∑ i, Z i k = if k = 0 then (q : ℝ) + 1 else 0 := by
    intro k; have := Z3 k 0; simpa [Z0] using this
  have wsum : ∑ i, w i = (q : ℝ) + 1 + s := by
    have := hw fun _ => 1
    simpa using this.symm
  -- the key sum over the small clusters
  have key : ∀ F : Fin (q + 1) → ℝ, ∀ k,
      ∑ i, F i * l i k + ∑ t, F (f t) * l (f t) k =
        (∑ i, F i * Z i k) / ((q : ℝ) + 1) - (∑ i, F i + ∑ t, F (f t)) * d k := by
    intro F k
    rw [hw fun i => F i * l i k, hw F, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (wpos i).ne'
    simp only [l]
    field_simp
  refine cfg_of_types (κ := Fin (p + 1) ⊕ Fin (q + 1) ⊕ Fin s)
    (γ := Fin p ⊕ Fin (q + 1) ⊕ Fin s) (by simp; omega) (by simp; omega) V L ?_ ?_ ?_ ?_ ?_
  · rintro (k | k | t)
    · simp [V, Hz]
    · simp only [V, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S]
      push_cast
      field_simp
      ring
    · simp [V]
  · rintro (k | k | t)
    · simp [L, ← Finset.sum_div, Hz]
    · have := key (fun _ => 1) k
      simp only [one_mul, Zcol] at this
      simp only [L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, this, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
      push_cast
      split_ifs
      · field_simp; linarith
      · simp
    · simp [L]; norm_num
  · rintro (k | k | t) (k' | k' | t')
    · simp only [V, L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_div_assoc,
        ← Finset.sum_div, H3, Fin.succ_inj, Sum.inl.injEq]
      split_ifs <;> simp [hP.ne']
    · simp [V, L, ← Finset.sum_mul, Hz]
    · simp [V, L]
    · simp only [V, L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
        ← Finset.sum_div, Hz]
      simp
    · have := key (fun i => Z i k) k'
      simp only [Z3] at this
      simp only [V, L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, this, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, S, Sum.inr.injEq, Sum.inl.injEq]
      push_cast
      split_ifs <;> field_simp <;> ring
    · simp [V, L]; ring
    · simp [V, L]
    · simp [V, L]
    · simp only [V, L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq]
      by_cases h : t = t'
      · subst h; simp; norm_num
      · have h' : ¬ t' = t := fun e => h e.symm
        simp [h, h', hf]
  · have hS : ∀ k, |S k| ≤ (p : ℝ) + 1 := by
      intro k
      calc |S k| ≤ |∑ i, Z i k| + |∑ t, Z (f t) k| := abs_add_le _ _
        _ ≤ ∑ i, |Z i k| + ∑ t, |Z (f t) k| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = (q : ℝ) + 1 + s := by simp [aZ]
        _ ≤ _ := hleR
    rintro (j | j | u) (k | k | t)
    · simp [V, aH]
    · simp only [V, Sum.elim_inl, Sum.elim_inr, abs_neg, abs_div, abs_of_pos hP]
      exact (div_le_one hP).2 (hS k)
    · simp [V]
    · simp [V]
    · simp [V, aZ]
    · simp only [V, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> simp
    · simp [V]
    · simp [V, aZ]
    · simp only [V, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> simp
  · -- the norms of the functionals
    have hl : ∀ i, ∑ k, |l i k| = 1 / w i - 1 / ((n : ℝ) + 1) := by
      intro i
      have h1 : ∀ k, |l i k| = 1 / (((q : ℝ) + 1) * w i) - d k := by
        intro k
        have hpos : 0 < ((q : ℝ) + 1) * w i := mul_pos hQ (wpos i)
        by_cases hk : k = 0
        · subst hk
          simp only [l, d, Z0, ite_true]
          refine abs_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hpos ?_))
          rcases w12 i with h | h <;> rw [h] <;> linarith
        · simp [l, d, hk, abs_div, aZ, abs_of_pos hQ, abs_of_pos (wpos i)]
      simp only [h1, Finset.sum_sub_distrib]
      have := (wpos i).ne'
      simp [d]; field_simp
    have hbig : (n : ℝ) ≤ n + (2 - ((n : ℝ) + 1) / ((p + 1 : ℕ) : ℝ)) := by
      have : ((n : ℝ) + 1) / ((p + 1 : ℕ) : ℝ) ≤ 2 := by
        push_cast; rw [div_le_iff₀ hP]; linarith
      linarith
    have hsmall : ∀ i, ∀ x : ℝ, (w i = 1 → x = 0) → (w i = 2 → x = 1 / 2) →
        ((n : ℝ) + 1) * (1 / w i - 1 / ((n : ℝ) + 1) + x) ≤ n := by
      intro i x h1 h2
      rcases w12 i with h | h
      · rw [h1 h, h]; apply le_of_eq; field_simp; ring
      · rw [h2 h, h]; apply le_of_eq; field_simp; ring
    rintro (j | i | u)
    · simp only [L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_div, aH, abs_neg,
        abs_of_pos hP]
      have : ∑ k, |d k| = 1 / ((n : ℝ) + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp only [d, ite_true]; exact abs_of_pos (by positivity)
        · intro k _ hk; simp [d, hk]
        · simp
      rw [this]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_zero,
        mul_zero, add_zero]
      push_cast
      apply le_of_eq; field_simp; ring
    · refine le_trans (le_of_eq ?_) ((hsmall i (∑ t, |if i = f t then (1 / 2 : ℝ) else 0|)
        (fun h => ?_) (fun h => ?_)).trans hbig)
      · simp [L, Fintype.sum_sum_type, hl]
      · by_cases hi : ∃ t, i = f t
        · obtain ⟨t, rfl⟩ := hi; rw [w2] at h; norm_num at h
        · push Not at hi; simp [hi]
      · by_cases hi : ∃ t, i = f t
        · obtain ⟨t, rfl⟩ := hi
          simp only [hf]
          rw [Finset.sum_eq_single t]
          · simp
          · intro t' _ h'; simp [h'.symm]
          · simp
        · push Not at hi; rw [w1 i hi] at h; norm_num at h
    · refine le_trans (le_of_eq ?_) ((hsmall (f u) (1 / 2)
        (fun h => ?_) (fun _ => rfl)).trans hbig)
      · simp only [L, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hl]
        have : ∑ t, |if u = t then (-1 / 2 : ℝ) else 0| = 1 / 2 := by
          rw [Finset.sum_eq_single u]
          · simp only [ite_true]; norm_num [abs_div]
          · intro t' _ h'; simp [h'.symm]
          · simp
        rw [this]; simp
      · rw [w2] at h; norm_num at h

lemma had_one : HadamardNumber 1 := ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by
  intro i j h; exact absurd (Subsingleton.elim i j) h⟩

lemma had_two : HadamardNumber 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp

/-- A Hadamard matrix of order 12. -/
def H12 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1;
     1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1;
     1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1;
     1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1;
     1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1;
     1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1;
     1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1;
     1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1;
     1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1;
     1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1;
     1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1]

lemma had_twelve : HadamardNumber 12 := by
  have h1 : ∀ i j, H12 i j * H12 i j = 1 := by decide
  have h2 : ∀ i j, i ≠ j → ∑ k, H12 i k * H12 j k = 0 := by decide
  refine ⟨fun i j => (H12 i j : ℝ), fun i j => ?_, fun i j h => ?_⟩
  · dsimp only
    rcases mul_self_eq_one_iff.1 (h1 i j) with h | h <;> simp [h]
  · dsimp only
    exact_mod_cast h2 i j h

lemma HadamardNumber.mul {a b : ℕ} (ha : HadamardNumber a) (hb : HadamardNumber b) :
    HadamardNumber (a * b) := by
  obtain ⟨A, A1, A2⟩ := ha
  obtain ⟨B, B1, B2⟩ := hb
  let e : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  refine ⟨fun i j => A (e i).1 (e j).1 * B (e i).2 (e j).2, fun i j => ?_, fun i j h => ?_⟩
  · dsimp only
    rcases A1 (e i).1 (e j).1 with h | h <;> rcases B1 (e i).2 (e j).2 with h' | h' <;>
      rw [h, h'] <;> norm_num
  · dsimp only
    rw [e.sum_comp fun k => A (e i).1 k.1 * B (e i).2 k.2 * (A (e j).1 k.1 * B (e j).2 k.2),
      Fintype.sum_prod_type]
    have : ∀ x y, A (e i).1 x * B (e i).2 y * (A (e j).1 x * B (e j).2 y) =
        A (e i).1 x * A (e j).1 x * (B (e i).2 y * B (e j).2 y) := fun x y => by ring
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases h1 : (e i).1 = (e j).1
    · have h2 : (e i).2 ≠ (e j).2 := fun h2 => h (e.injective (Prod.ext h1 h2))
      rw [B2 _ _ h2, mul_zero]
    · rw [A2 _ _ h1, zero_mul]

lemma HadamardNumber.pow {a : ℕ} (ha : HadamardNumber a) (k : ℕ) : HadamardNumber (a ^ k) := by
  induction k with
  | zero => simpa using had_one
  | succ k ih => rw [pow_succ]; exact ih.mul ha

/-- The upper bound for every Hadamard number `h` in `[(n + 1)/2, n + 1)`. -/
lemma cfg_main {h : ℕ} (hh : HadamardNumber h) (h1 : h < n + 1) (h2 : n + 1 ≤ 2 * h) :
    Cfg n (n + (2 - ((n : ℝ) + 1) / h)) := by
  obtain ⟨p, rfl⟩ : ∃ p, h = p + 1 := ⟨h - 1, by omega⟩
  let R := n - p
  have hR : R ≠ 0 := by omega
  have r1 := Nat.pow_log_le_self 2 hR
  have r2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) R
  set r := 2 ^ Nat.log 2 R with hr
  have r3 : 0 < r := by positivity
  have r4 : R < 2 * r := by rw [pow_succ] at r2; omega
  have hq : HadamardNumber (r - 1 + 1) := by
    rw [Nat.sub_add_cancel r3]; exact had_two.pow _
  exact cfg_cluster (q := r - 1) (s := R - r) hh hq (by omega) (by omega) (by omega)

/-! ### Density of the Hadamard numbers -/

lemma ratio (ε : ℝ) (hε : 0 < ε) : ∃ P Q : ℕ, HadamardNumber P ∧ HadamardNumber Q ∧ 0 < Q ∧
    (1 : ℝ) < P / Q ∧ (P : ℝ) / Q ≤ 1 + ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hle : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / Real.log (1 + ε))
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (div_pos hl2 hle) hm
    exact_mod_cast this
  obtain ⟨j, k, hk, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (Real.log 12 / Real.log 2) hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hsmall : |(k : ℝ) * Real.log 12 - j * Real.log 2| ≤ Real.log (1 + ε) := by
    have h1 : (k : ℝ) * Real.log 12 - j * Real.log 2 =
        (k * (Real.log 12 / Real.log 2) - j) * Real.log 2 := by field_simp
    rw [h1, abs_mul, abs_of_pos hl2]
    calc _ ≤ 1 / ((m : ℝ) + 1) * Real.log 2 := by gcongr
      _ ≤ Real.log (1 + ε) := by
        rw [div_lt_iff₀ hle] at hm
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith
  have hj : 0 < j := by
    by_contra hj
    have hj' : j ≤ 0 := not_lt.1 hj
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (j : ℝ) ≤ 0 := by exact_mod_cast hj'
    have h3 : (1 : ℝ) ≤ Real.log 12 / Real.log 2 := by
      rw [one_le_div hl2]; exact Real.log_le_log (by norm_num) (by norm_num)
    have h4 : (1 : ℝ) ≤ k * (Real.log 12 / Real.log 2) - j := by nlinarith
    have h5 : 1 / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have := (le_abs_self _).trans hjk
    linarith
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
  have ha : a ≠ 0 := by rintro rfl; simp at hk
  have hne : (12 : ℕ) ^ a ≠ 2 ^ b := by
    intro h
    have h3 : 3 ∣ 2 ^ b := h ▸ dvd_pow (by norm_num) ha
    have := Nat.prime_three.dvd_of_dvd_pow h3
    omega
  have hP : (0 : ℝ) < (12 : ℝ) ^ a := by positivity
  have hQ : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have e1 : (12 : ℝ) ^ a / 2 ^ b = Real.exp (a * Real.log 12 - b * Real.log 2) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)]
  have e2 : (2 : ℝ) ^ b / 12 ^ a = Real.exp (-(a * Real.log 12 - b * Real.log 2)) := by
    rw [Real.exp_neg, ← e1, inv_div]
  have e3 : Real.exp (Real.log (1 + ε)) = 1 + ε := Real.exp_log (by linarith)
  simp only [Int.cast_natCast] at hsmall
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨2 ^ b, 12 ^ a, had_two.pow _, had_twelve.pow _, by positivity, ?_, ?_⟩
    · push_cast
      rw [one_lt_div hP]; exact_mod_cast h
    · push_cast
      rw [e2, ← e3]
      exact Real.exp_le_exp.2 ((neg_le_abs _).trans hsmall)
  · refine ⟨12 ^ a, 2 ^ b, had_twelve.pow _, had_two.pow _, by positivity, ?_, ?_⟩
    · push_cast
      rw [one_lt_div hQ]; exact_mod_cast h
    · push_cast
      rw [e1, ← e3]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans hsmall)

/-- Beyond some point, every interval `[x, (1 + ε) x]` contains a Hadamard number. -/
lemma dense (ε : ℝ) (hε : 0 < ε) : ∃ X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x →
    ∃ h : ℕ, HadamardNumber h ∧ x ≤ h ∧ (h : ℝ) ≤ (1 + ε) * x := by
  obtain ⟨P, Q, hP, hQ, hQ0, h1, h2⟩ := ratio ε hε
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt 2 h1
  refine ⟨(Q : ℝ) ^ K, by positivity, fun x hx => ?_⟩
  have hQK : (0 : ℝ) < (Q : ℝ) ^ K := by positivity
  obtain ⟨t, t1, t2⟩ := exists_nat_pow_near ((one_le_div hQK).2 hx) (one_lt_two (α := ℝ))
  have hy : (0 : ℝ) < (Q : ℝ) ^ K * 2 ^ t := by positivity
  rw [le_div_iff₀ hQK] at t1
  rw [div_lt_iff₀ hQK] at t2
  obtain ⟨m, m1, m2⟩ := exists_nat_pow_near
    ((one_le_div hy).2 (by linarith : (Q : ℝ) ^ K * 2 ^ t ≤ x)) h1
  have hmK : m < K := by
    by_contra h
    have h3 : ((P : ℝ) / Q) ^ K ≤ ((P : ℝ) / Q) ^ m := pow_le_pow_right₀ h1.le (not_lt.1 h)
    have h4 : x / ((Q : ℝ) ^ K * 2 ^ t) < 2 := by
      rw [div_lt_iff₀ hy]; rw [pow_succ] at t2; linarith
    linarith
  obtain ⟨u, rfl⟩ : ∃ u, K = m + 1 + u := ⟨K - (m + 1), by omega⟩
  have hx0 : 0 < x := lt_of_lt_of_le hQK hx
  have hval : ((P ^ (m + 1) * Q ^ u * 2 ^ t : ℕ) : ℝ) =
      ((P : ℝ) / Q) ^ (m + 1) * ((Q : ℝ) ^ (m + 1 + u) * 2 ^ t) := by
    push_cast
    rw [div_pow, pow_add (Q : ℝ) (m + 1) u]
    field_simp
  refine ⟨P ^ (m + 1) * Q ^ u * 2 ^ t, ((hP.pow _).mul (hQ.pow _)).mul (had_two.pow _), ?_, ?_⟩
  · rw [hval]
    rw [div_lt_iff₀ hy] at m2
    exact m2.le
  · rw [hval, pow_succ]
    rw [le_div_iff₀ hy] at m1
    have h0 : (0 : ℝ) ≤ (P : ℝ) / Q := by linarith
    calc ((P : ℝ) / Q) ^ m * (P / Q) * ((Q : ℝ) ^ (m + 1 + u) * 2 ^ t)
        = (P / Q) * (((P : ℝ) / Q) ^ m * ((Q : ℝ) ^ (m + 1 + u) * 2 ^ t)) := by ring
      _ ≤ (P / Q) * x := by gcongr
      _ ≤ (1 + ε) * x := by gcongr

/-! ### Assembly -/

lemma sandwich (hn : 1 ≤ n) {T M : Set (E n)} (hT : IsSimplex T)
    (hM : IsParallelotope M ∨ IsCrossPolytope M) :
    (n : ℝ) ≤ dctr T M ∧ dctr T M ≤ dcen T M ∧ (∀ mu : ℝ, 0 < mu → Cfg n mu → dcen T M ≤ mu) ∧
      dcen T M < n + 1 ∧ (∀ h : ℕ, HadamardNumber h → h < n + 1 → n + 1 ≤ 2 * h →
        dcen T M ≤ n + (2 - ((n : ℝ) + 1) / h)) ∧
      (HadamardNumber (n + 1) → dctr T M = n ∧ dcen T M = n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hMg : Good M ∧ ∃ p, IsCenter p M := by
    rcases hM with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨cube_good.image a, _, cube_center.image a⟩
    · exact ⟨cross_good.image a, _, cross_center.image a⟩
  obtain ⟨hMg, p, hp⟩ := hMg
  have hsub : Scen T M ⊆ Sctr T M := cen_sub_ctr hT hMg hp
  have hlow : ∀ lam ∈ Sctr T M, (n : ℝ) ≤ lam := fun lam h => lower_ctr hT h
  have hbdd : BddBelow (Sctr T M) := ⟨n, hlow⟩
  have hup : ∀ mu : ℝ, 0 < mu → Cfg n mu → dcen T M ≤ mu := fun mu h0 h =>
    csInf_le (hbdd.mono hsub) (scen_of_cfg hT hM h0 h)
  have hpos : ∀ h : ℕ, h < n + 1 → n + 1 ≤ 2 * h → 0 < (n : ℝ) + (2 - ((n : ℝ) + 1) / h) := by
    intro h _ h2
    have h3 : ((n : ℝ) + 1) ≤ 2 * h := by exact_mod_cast h2
    have h4 : (0 : ℝ) < h := by linarith
    have : ((n : ℝ) + 1) / h ≤ 2 := by rw [div_le_iff₀ h4]; linarith
    linarith
  have hh : ∀ h : ℕ, HadamardNumber h → h < n + 1 → n + 1 ≤ 2 * h →
      dcen T M ≤ n + (2 - ((n : ℝ) + 1) / h) := fun h h0 h1 h2 =>
    hup _ (hpos h h1 h2) (cfg_main h0 h1 h2)
  -- the largest power of two up to `n`
  have r1 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have r2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  rw [pow_succ] at r2
  have hne : (Scen T M).Nonempty :=
    ⟨_, scen_of_cfg hT hM (hpos (2 ^ Nat.log 2 n) (by omega) (by omega))
      (cfg_main (had_two.pow _) (by omega) (by omega))⟩
  have hA : (n : ℝ) ≤ dctr T M := le_csInf (hne.mono hsub) hlow
  have hB : dctr T M ≤ dcen T M := csInf_le_csInf hbdd hne hsub
  refine ⟨hA, hB, hup, ?_, hh, fun h => ?_⟩
  · refine (hh _ (had_two.pow (Nat.log 2 n)) (by omega) (by omega)).trans_lt ?_
    have h3 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le r1
    have h4 : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
    have : 1 < ((n : ℝ) + 1) / ((2 ^ Nat.log 2 n : ℕ) : ℝ) := (one_lt_div h4).2 h3
    linarith
  · have := hup n hn0 (cfg_hadamard h)
    exact ⟨le_antisymm (hB.trans this) hA, le_antisymm this (hA.trans hB)⟩

theorem solution : Statement := by
  refine ⟨fun n hn T M hT hM => ?_, fun ε hε => ?_⟩
  · obtain ⟨h1, h2, -, h3, h4, h5⟩ := sandwich hn hT hM
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨X, hX, hd⟩ := dense (min (ε / 2) (1 / 2)) (by positivity)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * X)
    refine ⟨n₀ + 1, fun n hn T M hT hM => ?_⟩
    obtain ⟨h1, h2, -, -, h4, -⟩ := sandwich (by omega : 1 ≤ n) hT hM
    refine ⟨h1, h2, ?_⟩
    have hnR : (n₀ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    obtain ⟨h, a1, a2, a3⟩ := hd (((n : ℝ) + 1) / 2) (by linarith)
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have m1 := min_le_left (ε / 2) (1 / 2 : ℝ)
    have m2 := min_le_right (ε / 2) (1 / 2 : ℝ)
    have b1 : (h : ℝ) < n + 1 := by nlinarith
    have b2 : (n : ℝ) + 1 ≤ 2 * h := by linarith
    have b0 : (0 : ℝ) < h := by linarith
    refine (h4 h a1 (by exact_mod_cast b1) (by exact_mod_cast b2)).trans ?_
    have b3 : (h : ℝ) ≤ (1 + ε / 2) * (((n : ℝ) + 1) / 2) :=
      a3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have : 2 - ε ≤ ((n : ℝ) + 1) / h := by
      rw [le_div_iff₀ b0]
      by_cases h2ε : 2 - ε ≤ 0
      · nlinarith
      · push Not at h2ε
        calc (2 - ε) * h ≤ (2 - ε) * ((1 + ε / 2) * (((n : ℝ) + 1) / 2)) := by gcongr
          _ ≤ (n : ℝ) + 1 := by nlinarith [mul_pos hN (mul_pos hε hε)]
    linarith

end Swarm
