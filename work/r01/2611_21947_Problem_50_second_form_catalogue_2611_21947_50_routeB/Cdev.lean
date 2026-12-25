import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A convex body in `E`: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `K` is centrally symmetric: it is mapped to itself by the reflection in some point `c`. -/
def IsCentrallySymmetric (K : Set E) : Prop := ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach–Mazur distance (Definition 1 of the source): the infimum of all `r > 0` such that
`D ⊆ a(C) ⊆ h(D)` for some invertible affine map `a` and some homothety `h` with ratio `r`
(and arbitrary centre `p`). -/
noncomputable def dBM (C D : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (a : E ≃ᵃ[ℝ] E) (p : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p r '' D}

/-- The Euclidean unit ball `B`. -/
def ball3 : Set E := {x | ‖x‖ ≤ 1}

/-- The octahedron `B_1^3`. -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

/-- The cube `B_∞^3`. -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}

/-- Problem 50 of S. Szarek et al., "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, answered with the linear rate: there is an absolute constant `C` such that for every
centrally symmetric convex body `K` in `ℝ³` and every `ε > 0`, if `d_BM(K, B) ≥ √3 - ε` then
`min {d_BM(K, B_1^3), d_BM(K, B_∞^3)} - 1` is at most `C ε` in absolute value, i.e. is `O(ε)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ K : Set E, IsConvexBody K → IsCentrallySymmetric K →
    Real.sqrt 3 - ε ≤ dBM K ball3 →
      |min (dBM K octahedron) (dBM K cube) - 1| ≤ C * ε


/-! ### Norms on `E` and the optimal position -/

/-- `g` is a norm on `E` (as a bare function). -/
structure Nrm (g : E → ℝ) : Prop where
  cont : Continuous g
  add : ∀ x y, g (x + y) ≤ g x + g y
  smul : ∀ (t : ℝ) x, g (t • x) = |t| * g x
  pos : ∀ x, x ≠ 0 → 0 < g x

lemma Nrm.zero {g : E → ℝ} (h : Nrm g) : g 0 = 0 := by
  have := h.smul 0 0; simpa using this

lemma Nrm.nonneg {g : E → ℝ} (h : Nrm g) (x : E) : 0 ≤ g x := by
  by_cases hx : x = 0
  · rw [hx, h.zero]
  · exact (h.pos x hx).le

lemma Nrm.neg {g : E → ℝ} (h : Nrm g) (x : E) : g (-x) = g x := by
  have := h.smul (-1) x; simpa using this

lemma sphere_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one

lemma exists_opt {g : E → ℝ} (hg : Nrm g) : ∃ (T : E →L[ℝ] E) (d : ℝ),
    (∀ x, g x ≤ ‖T x‖ ∧ ‖T x‖ ≤ d * g x) ∧
    ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
  sorry

lemma inner3 (u v : E) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma main_norm {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      (∃ z : Fin 3 → E, (∀ i x, |⟪z i, x⟫| ≤ g x) ∧ ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧
        (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) ∨
      (∃ y : Fin 3 → E, (∀ i, g (y i) ≤ 1) ∧ ∀ t : Fin 3 → ℝ,
        (1 - 100 * κ) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) := by
  sorry

/-! ### From norms back to bodies -/

/-- If `D ⊆ L K' ⊆ ρ D`, where `K' = {g' ≤ 1}` is a linear image of a translate of `K`, then `1 ≤ d_BM(K,D) ≤ ρ`. -/
lemma dBM_le {K D : Set E} {c : E} {g : E → ℝ} (hK : ∀ x, x ∈ K ↔ g (x - c) ≤ 1) (e L : E ≃ₗ[ℝ] E)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : Bornology.IsBounded D) (hD2 : D.Nontrivial)
    (h1 : ∀ x ∈ D, g (e.symm (L.symm x)) ≤ 1) (h2 : ∀ x, g (e.symm x) ≤ 1 → ρ⁻¹ • L x ∈ D) :
    1 ≤ dBM K D ∧ dBM K D ≤ ρ := by
  have mem : ρ ∈ {r : ℝ | 0 < r ∧ ∃ (a : E ≃ᵃ[ℝ] E) (p : E),
      D ⊆ a '' K ∧ a '' K ⊆ AffineMap.homothety p r '' D} := by
    refine ⟨hρ, (AffineEquiv.constVAdd ℝ E (-c)).trans (e.trans L).toAffineEquiv, 0, ?_, ?_⟩
    · intro x hx
      refine ⟨c + e.symm (L.symm x), (hK _).2 (by simpa using h1 x hx), ?_⟩
      simp
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨ρ⁻¹ • L (e (x - c)), h2 _ (by simpa using (hK x).1 hx), ?_⟩
      simp [AffineMap.homothety_apply, smul_smul, hρ.ne', sub_eq_neg_add]
  constructor
  · refine le_csInf ⟨ρ, mem⟩ ?_
    rintro r ⟨hr, a, p, h3, h4⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hD2
    have hdiam : 0 < Metric.diam D :=
      (dist_pos.2 hxy).trans_le (Metric.dist_le_diam_of_mem hD hx hy)
    have : Metric.diam D ≤ r * Metric.diam D := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
      obtain ⟨u', hu', rfl⟩ := h4 (h3 hu)
      obtain ⟨v', hv', rfl⟩ := h4 (h3 hv)
      have : dist (AffineMap.homothety p r u') (AffineMap.homothety p r v') = r * dist u' v' := by
        rw [dist_eq_norm, dist_eq_norm, AffineMap.homothety_apply, AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub]
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
      rw [this]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD hu' hv') hr.le
    nlinarith
  · exact csInf_le ⟨0, fun r hr => hr.1.le⟩ mem

lemma coord_le_norm (x : E) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma norm_sq3 (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]; ring

lemma cube_norm {x : E} (hx : x ∈ cube) : ‖x‖ ≤ Real.sqrt 3 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq3]
  have := fun i => sq_le_one_iff_abs_le_one (x i) |>.2 (hx i)
  linarith [this 0, this 1, this 2]

lemma octa_sub_cube : octahedron ⊆ cube := fun x hx i =>
  (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hx

lemma cube_bdd : Bornology.IsBounded cube :=
  (Metric.isBounded_closedBall (x := (0 : E)) (r := Real.sqrt 3)).subset fun _ hx =>
    mem_closedBall_zero_iff.2 (cube_norm hx)

lemma nontriv {D : Set E} (h : octahedron ⊆ D) : D.Nontrivial := by
  refine ⟨0, h (by simp [octahedron]), EuclideanSpace.single 0 1, h ?_, fun h => ?_⟩
  · simp [octahedron, Fin.sum_univ_three]
  · have := congrArg (fun x : E => x 0) h
    simp at this

lemma nrm_gauge {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hs : ∀ x ∈ K, -x ∈ K) : Nrm (gauge K) ∧ ∀ x, x ∈ K ↔ gauge K x ≤ 1 := by
  have hn : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have ha : Absorbent ℝ K := absorbent_nhds_zero hn
  refine ⟨⟨continuous_gauge hv hn, gauge_add_le hv ha, fun t x => ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · rcases le_total 0 t with h | h
    · rw [gauge_smul_of_nonneg h, abs_of_nonneg h, smul_eq_mul]
    · have : t • x = -((-t) • x) := by simp
      rw [this, gauge_neg hs, gauge_smul_of_nonneg (by linarith), abs_of_nonpos h, smul_eq_mul]
  · exact (gauge_pos ha ((NormedSpace.isVonNBounded_iff ℝ).2 hc.isBounded)).2 hx
  · rw [gauge_le_one_iff_mem_closure hv hn, hc.isClosed.closure_eq]

/-- every functional on `E` in terms of an injective triple of inner products -/
lemma triple_equiv (z : Fin 3 → E) (hz : ∀ x, (∀ i, ⟪z i, x⟫ = 0) → x = 0) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x i, L x i = ⟪z i, x⟫ := by
  let L0 : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 fun i => ⟪z i, x⟫
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun r x => by ext i; simp [inner_smul_right] }
  have hL0 : ∀ x i, L0 x i = ⟪z i, x⟫ := fun x i => rfl
  have inj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hz x fun i => by rw [← hL0, hx]; rfl
  exact ⟨LinearEquiv.ofInjectiveEndo L0 inj, fun x i => rfl⟩

lemma comb_equiv (y : Fin 3 → E) (hy : ∀ t : Fin 3 → ℝ, ∑ i, t i • y i = 0 → t = 0) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x, L x = ∑ i, x i • y i := by
  let L0 : E →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, x i • y i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul, Finset.smul_sum] }
  have inj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hy (fun i => x i) hx
    ext i
    exact congrFun this i
  exact ⟨LinearEquiv.ofInjectiveEndo L0 inj, fun x => rfl⟩

lemma nrm_convex {g : E → ℝ} (hg : Nrm g) (r : ℝ) : Convex ℝ {x | g x ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  calc g (a • x + b • y) ≤ a * g x + b * g y := by
        have := hg.add (a • x) (b • y)
        rwa [hg.smul, hg.smul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

lemma cube_case {g : E → ℝ} (hg : Nrm g) {η : ℝ} (hη : η < 1) (z : Fin 3 → E)
    (h1 : ∀ i x, |⟪z i, x⟫| ≤ g x)
    (h2 : ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧ (1 - η) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x ∈ cube, g (L.symm x) ≤ 1) ∧ ∀ x, g x ≤ 1 → ((1 - η)⁻¹)⁻¹ • L x ∈ cube := by
  have h1η : 0 < 1 - η := by linarith
  have indep : ∀ t : Fin 3 → ℝ, ∑ i, t i • z i = 0 → t = 0 := by
    intro t ht
    obtain ⟨q, -, hq⟩ := h2 t
    have : ∑ i, t i * ⟪z i, q⟫ = 0 := by
      have := congrArg (fun v : E => ⟪v, q⟫) ht
      simpa [sum_inner, inner_smul_left] using this
    rw [this, abs_zero] at hq
    have hs : ∑ i, |t i| ≤ 0 := by
      by_contra hcon
      have := mul_pos h1η (not_le.1 hcon)
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (t i)).1
      (le_antisymm hs (Finset.sum_nonneg fun i _ => abs_nonneg (t i)))
    funext i
    exact abs_eq_zero.1 (this i (Finset.mem_univ i))
  obtain ⟨M, hM⟩ := comb_equiv z indep
  obtain ⟨L, hL⟩ := triple_equiv z fun x hx => by
    obtain ⟨w, rfl⟩ := M.surjective x
    have : ⟪M w, M w⟫ = 0 := by
      nth_rw 1 [hM w]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hx i, mul_zero]
    exact inner_self_eq_zero.1 this
  have inc : ∀ x, (∀ i, |⟪z i, x⟫| ≤ 1 - η) → g x ≤ 1 := by
    intro x hx
    by_contra hcon
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (nrm_convex hg 1)
      (isClosed_le hg.cont continuous_const) (show x ∉ {x | g x ≤ 1} from hcon)
    obtain ⟨w, hw⟩ := M.surjective ((InnerProductSpace.toDual ℝ E).symm f)
    have hfv : ∀ v, f v = ∑ i, w i * ⟪z i, v⟫ := by
      intro v
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := f), ← hw, hM, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left]; rfl
    obtain ⟨q, hq, hq2⟩ := h2 fun i => w i
    rw [← hfv] at hq2
    have b1 := hf q hq
    have b2 := hf (-q) (by simpa [hg.neg] using hq)
    rw [map_neg] at b2
    have b3 : |f q| < u := abs_lt.2 ⟨by linarith, b1⟩
    have b4 : f x ≤ (1 - η) * ∑ i, |w i| := by
      rw [hfv, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc w i * ⟪z i, x⟫ ≤ |w i * ⟪z i, x⟫| := le_abs_self _
        _ = |w i| * |⟪z i, x⟫| := abs_mul _ _
        _ ≤ |w i| * (1 - η) := mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
        _ = _ := mul_comm _ _
    linarith
  refine ⟨L.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero h1η.ne')), ?_, ?_⟩
  · intro x hx
    apply inc
    intro i
    obtain ⟨v, rfl⟩ := (L.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero h1η.ne'))).surjective x
    rw [LinearEquiv.symm_apply_apply]
    have := hx i
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, PiLp.smul_apply, hL,
      smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h1η)] at this
    rwa [inv_mul_le_iff₀ h1η, mul_one] at this
  · intro x hx i
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, inv_inv, smul_smul,
      mul_inv_cancel₀ h1η.ne', one_smul, hL]
    exact (h1 i x).trans hx

lemma octa_case {g : E → ℝ} (hg : Nrm g) {η : ℝ} (hη : η < 1) (y : Fin 3 → E)
    (h1 : ∀ i, g (y i) ≤ 1)
    (h2 : ∀ t : Fin 3 → ℝ, (1 - η) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x ∈ octahedron, g (L.symm x) ≤ 1) ∧
      ∀ x, g x ≤ 1 → ((1 - η)⁻¹)⁻¹ • L x ∈ octahedron := by
  have h1η : 0 < 1 - η := by linarith
  have indep : ∀ t : Fin 3 → ℝ, ∑ i, t i • y i = 0 → t = 0 := by
    intro t ht
    have hq := h2 t
    rw [ht, hg.zero] at hq
    have hs : ∑ i, |t i| ≤ 0 := by
      by_contra hcon
      have := mul_pos h1η (not_le.1 hcon)
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (t i)).1
      (le_antisymm hs (Finset.sum_nonneg fun i _ => abs_nonneg (t i)))
    funext i
    exact abs_eq_zero.1 (this i (Finset.mem_univ i))
  obtain ⟨M, hM⟩ := comb_equiv y indep
  refine ⟨M.symm, fun x hx => ?_, fun x hx => ?_⟩
  · rw [LinearEquiv.symm_symm, hM, Fin.sum_univ_three]
    have hx' : |x 0| + |x 1| + |x 2| ≤ 1 := by
      have : ∑ i, |x i| ≤ 1 := hx
      rwa [Fin.sum_univ_three] at this
    have a1 := hg.add (x 0 • y 0 + x 1 • y 1) (x 2 • y 2)
    have a2 := hg.add (x 0 • y 0) (x 1 • y 1)
    rw [hg.smul] at a1 a2
    rw [hg.smul] at a2
    have m : ∀ i, |x i| * g (y i) ≤ |x i| := fun i => by
      simpa using mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg (x i))
    linarith [m 0, m 1, m 2]
  · obtain ⟨w, rfl⟩ := M.surjective x
    have := h2 fun i => w i
    rw [← hM] at this
    change ∑ i, |(((1 - η)⁻¹)⁻¹ • M.symm (M w)) i| ≤ 1
    simp only [inv_inv, LinearEquiv.symm_apply_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos h1η, ← Finset.mul_sum]
    exact this.trans hx

/-- `K` in optimal position, with everything we need. -/
theorem solution : Statement := by
  refine ⟨50000, fun ε hε K ⟨hKc, hKv, hKi⟩ ⟨c, hKs⟩ hK => ?_⟩
  -- translate the centre to the origin
  set K0 : Set E := (fun x => x + c) ⁻¹' K with hK0
  have c0 : IsCompact K0 := (Homeomorph.addRight c).isCompact_preimage.2 hKc
  have v0 : Convex ℝ K0 := hKv.translate_preimage_left c
  have s0 : ∀ x ∈ K0, -x ∈ K0 := by
    intro x hx
    have := hKs _ hx
    have e : (2 : ℝ) • c - (x + c) = -x + c := by rw [two_smul]; abel
    rw [e] at this
    exact this
  have i0 : (0 : E) ∈ interior K0 := by
    obtain ⟨x, hx⟩ := hKi
    have hx1 : x - c ∈ interior K0 := by
      rw [hK0, ← (Homeomorph.addRight c).preimage_interior]
      simpa using hx
    have hx2 : -(x - c) ∈ K0 := s0 _ (interior_subset hx1)
    have := v0.combo_interior_self_mem_interior hx1 hx2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    rw [smul_neg, add_neg_cancel]
  obtain ⟨hg0, hmem⟩ := nrm_gauge c0 v0 i0 s0
  have hKg : ∀ x, x ∈ K ↔ gauge K0 (x - c) ≤ 1 := fun x => by
    rw [← hmem]; simp [hK0]
  obtain ⟨T, d, hT, hopt⟩ := exists_opt hg0
  have Tinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h1 := hg0.pos x hne
    have h2 := (hT x).1
    have : T x = 0 := hx
    rw [this, norm_zero] at h2
    linarith
  set e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo T.toLinearMap Tinj with he
  have heT : ∀ x, e x = T x := fun x => rfl
  set g : E → ℝ := fun x => gauge K0 (e.symm x) with hgdef
  have ecs : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hg : Nrm g := by
    refine ⟨hg0.cont.comp ecs, fun x y => ?_, fun t x => ?_, fun x hx => ?_⟩
    · simp only [hgdef, map_add]; exact hg0.add _ _
    · simp only [hgdef, map_smul]; exact hg0.smul _ _
    · exact hg0.pos _ (by simpa using hx)
  have hpos : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x := fun x => by
    have := hT (e.symm x)
    rwa [← heT, LinearEquiv.apply_symm_apply] at this
  have hoptg : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
    intro T' r h
    refine hopt (T'.comp T) r fun x => ?_
    have := h (T x)
    simp only [hgdef, ← heT, LinearEquiv.symm_apply_apply] at this
    simpa [← heT] using this
  have hd1 : 1 ≤ d := by
    obtain ⟨u, hu⟩ := sphere_ne
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have h1 := hg.pos u hu0
    have h2 := (hpos u).1.trans (hpos u).2
    by_contra hcon
    nlinarith
  have hd0 : 0 < d := by linarith
  obtain ⟨hd3, hstab⟩ := main_norm hg hd0 hpos hoptg
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3' : 0 < Real.sqrt 3 := by positivity
  have s32 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hds : d ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le hd3
  -- the distance to the ball is at most `d`
  have hball : dBM K ball3 ≤ d := by
    have bb : Bornology.IsBounded ball3 :=
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun _ hx =>
        mem_closedBall_zero_iff.2 hx
    have bn : ball3.Nontrivial := by
      refine ⟨0, by simp [ball3], EuclideanSpace.single 0 1, by simp [ball3], fun h => ?_⟩
      have := congrArg (fun x : E => x 0) h
      simp at this
    refine (dBM_le hKg e (LinearEquiv.refl ℝ E) hd0 bb bn (fun x hx => ?_) fun x hx => ?_).2
    · exact (hpos x).1.trans hx
    · change ‖d⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hd0).le, inv_mul_le_iff₀ hd0]
      have : g x ≤ 1 := hx
      nlinarith [(hpos x).2]
  have hlow : Real.sqrt 3 - ε ≤ d := hK.trans hball
  -- crude bounds, valid for all `K`
  have crude : ∀ D : Set E, octahedron ⊆ D → D ⊆ cube → 1 ≤ dBM K D ∧ dBM K D ≤ 6 := by
    intro D hD1 hD2
    refine dBM_le hKg e (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne') (by norm_num)
      (cube_bdd.subset hD2) (nontriv hD1) (fun x hx => ?_) fun x hx => ?_
    · refine (hpos _).1.trans ?_
      obtain ⟨v, rfl⟩ := (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne').surjective x
      rw [LinearEquiv.symm_apply_apply]
      have := cube_norm (hD2 hx)
      rw [LinearEquiv.smulOfNeZero_apply, norm_smul, Real.norm_of_nonneg s3'.le] at this
      nlinarith
    · apply hD1
      have hx1 : g x ≤ 1 := hx
      have hx2 : ‖x‖ ≤ Real.sqrt 3 := by nlinarith [(hpos x).2]
      change ∑ i, |((6 : ℝ)⁻¹ • (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne') x) i| ≤ 1
      simp only [LinearEquiv.smulOfNeZero_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos s3', ← Finset.mul_sum]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]
      have hs : ∑ i, |x i| ≤ 3 := by
        rw [Fin.sum_univ_three]
        have h2 : ‖x‖ ^ 2 ≤ 3 := by rw [← s3]; exact pow_le_pow_left₀ (norm_nonneg x) hx2 2
        rw [norm_sq3, ← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)] at h2
        nlinarith [sq_nonneg (|x 0| - 1), sq_nonneg (|x 1| - 1), sq_nonneg (|x 2| - 1)]
      have hs0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
  obtain ⟨o1, o2⟩ := crude octahedron subset_rfl octa_sub_cube
  obtain ⟨q1, q2⟩ := crude cube octa_sub_cube subset_rfl
  have hmin1 : 1 ≤ min (dBM K octahedron) (dBM K cube) := le_min o1 q1
  rw [abs_of_nonneg (by linarith)]
  rcases le_or_gt ε (1/10000) with hs | hs
  · have hd4 : 3 ≤ d ^ 2 * (1 + 3 * ε) := by
      have h1 : (Real.sqrt 3 - ε) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) hlow 2
      have h2 : 3 - 4 * ε ≤ d ^ 2 := by nlinarith
      nlinarith
    have hη : 100 * ε < 1 := by linarith
    have hη0 : 0 < 1 - 100 * ε := by linarith
    have hρ : (1 - 100 * ε)⁻¹ ≤ 1 + 200 * ε := by
      rw [inv_le_iff_one_le_mul₀ hη0]; nlinarith
    rcases hstab ε hε hs hd4 with ⟨z, hz1, hz2⟩ | ⟨y, hy1, hy2⟩
    · obtain ⟨L, hL1, hL2⟩ := cube_case hg hη z hz1 hz2
      have := (dBM_le hKg e L (inv_pos.2 hη0) cube_bdd (nontriv octa_sub_cube) hL1 hL2).2
      have := min_le_right (dBM K octahedron) (dBM K cube)
      linarith
    · obtain ⟨L, hL1, hL2⟩ := octa_case hg hη y hy1 hy2
      have := (dBM_le hKg e L (inv_pos.2 hη0) (cube_bdd.subset octa_sub_cube)
        (nontriv subset_rfl) hL1 hL2).2
      have := min_le_left (dBM K octahedron) (dBM K cube)
      linarith
  · have := min_le_right (dBM K octahedron) (dBM K cube)
    linarith

end Swarm
