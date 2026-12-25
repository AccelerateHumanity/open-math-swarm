import Mathlib
open scoped RealInnerProductSpace
open Filter Topology
namespace Swarm

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The Banach-Mazur distance of Definition 1. -/
noncomputable def bmDist (C D : Set E) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E ≃ᵃ[ℝ] E) (z : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety z l '' D}

/-- cube -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}
/-- octahedron -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

/-- the sign attached to a boolean -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma inner3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma bmDist_le {K D : Set E} (S : E ≃ₗ[ℝ] E) (c : E) {l : ℝ} (hl : 0 < l)
    (h1 : D ⊆ S '' ((fun x => x - c) '' K)) (h2 : ∀ x ∈ K, ∃ d ∈ D, S (x - c) = l • d) :
    bmDist K D ≤ l := by
  apply csInf_le ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
  refine ⟨hl, (AffineEquiv.constVAdd ℝ E (-c)).trans S.toAffineEquiv, 0, ?_, ?_⟩
  · intro d hd
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := h1 hd
    refine ⟨x, hx, ?_⟩
    rw [← h]; simp [sub_eq_neg_add]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd, h⟩ := h2 x hx
    refine ⟨d, hd, ?_⟩
    simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    rw [← h]; simp [sub_eq_neg_add]

/-- Bipolar separation: a point outside a closed convex set containing `0`. -/
lemma sep {K : Set E} (hc : Convex ℝ K) (hcl : IsClosed K) (h0 : (0:E) ∈ K) {x : E}
    (hx : x ∉ K) : ∃ u : E, (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧ 1 < ⟪x, u⟫ := by
  obtain ⟨f, c, h1, h2⟩ := geometric_hahn_banach_closed_point hc hcl hx
  have hc0 : 0 < c := by simpa using h1 0 h0
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hv : ∀ y, ⟪y, v⟫ = f y := fun y => by
    rw [real_inner_comm]; simp [v]
  refine ⟨c⁻¹ • v, fun k hk => ?_, ?_⟩
  · rw [inner_smul_right, hv, inv_mul_le_iff₀ hc0]; linarith [h1 k hk]
  · rw [inner_smul_right, hv, lt_inv_mul_iff₀ hc0]; linarith

/-- Uniform strict decrease under a first-order perturbation. -/
lemma pert {Y : Set E} (hY : IsCompact Y) (l : E → ℝ) (hl : Continuous l) (m N : ℝ)
    (hN : 0 ≤ N) (h1 : ∀ y ∈ Y, ‖y‖^2 ≤ m) (h2 : ∀ y ∈ Y, ‖y‖^2 = m → l y < 0) :
    ∃ t0 > 0, ∀ t, 0 < t → t ≤ t0 → ∃ δ > 0, ∀ y ∈ Y,
      ‖y‖^2 + 2 * t * l y + t^2 * N ≤ m - δ := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun t _ _ => ⟨1, one_pos, by simp⟩⟩
  obtain ⟨y0, hy0, hmin⟩ := hY.exists_isMinOn hne
    (f := fun y => max (m - ‖y‖^2) (-l y)) (by fun_prop)
  obtain ⟨y1, hy1, hmax⟩ := hY.exists_isMaxOn hne (f := fun y => |l y|) (by fun_prop)
  set c := max (m - ‖y0‖^2) (-l y0) with hcdef
  set L := |l y1|
  have hL : 0 ≤ L := abs_nonneg _
  have hc : 0 < c := by
    rcases (h1 y0 hy0).lt_or_eq with h | h
    · exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right (by linarith [h2 y0 hy0 h])
  have hD : 0 < 2 * L + N + c + 1 := by positivity
  refine ⟨min 1 (c / (2 * L + N + c + 1)), by positivity, fun t ht ht0 => ⟨t * c, by positivity, ?_⟩⟩
  intro y hy
  have ht1 : t ≤ 1 := ht0.trans (min_le_left _ _)
  have ht2 : t * (2 * L + N + c + 1) ≤ c := by
    rw [← le_div_iff₀ hD]; exact ht0.trans (min_le_right _ _)
  have hly : |l y| ≤ L := hmax hy
  have hly' := (abs_le.1 hly)
  have hm : c ≤ max (m - ‖y‖^2) (-l y) := hmin hy
  have htt : t^2 * N ≤ t * N := by nlinarith [mul_nonneg ht.le hN]
  rcases le_max_iff.1 hm with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hly'.2 ht.le]
  · have : t * N ≤ c := by nlinarith [mul_nonneg ht.le hL, mul_pos ht hc]
    nlinarith [h1 y hy, mul_le_mul_of_nonneg_left h ht.le, mul_le_mul_of_nonneg_left this ht.le]

/-- An optimal position admits no first-order improvement. -/
lemma no_improve {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall (0:E) 1 ⊆ K) (hR : K ⊆ Metric.closedBall (0:E) r)
    (hopt : ∀ (S : E ≃ₗ[ℝ] E) (ρ : ℝ), 0 < ρ → Metric.closedBall (0:E) 1 ⊆ S '' K →
      S '' K ⊆ Metric.closedBall (0:E) ρ → r ≤ ρ)
    (F : E →L[ℝ] E) (hF : ∀ x y, ⟪F x, y⟫ = ⟪x, F y⟫)
    (h1 : ∀ x ∈ K, ‖x‖ = r → ⟪x, F x⟫ < 0)
    (h2 : ∀ u : E, (∀ k ∈ K, ⟪k, u⟫ ≤ 1) → ‖u‖ = 1 → 0 < ⟪u, F u⟫) : False := by
  have h0 : (0:E) ∈ K := hB (by simp)
  set P : Set E := {u | ∀ k ∈ K, ⟪k, u⟫ ≤ 1} with hP
  have hP1 : ∀ u ∈ P, ‖u‖ ≤ 1 := by
    intro u hu
    by_cases h : u = 0
    · simp [h]
    have hn : 0 < ‖u‖ := norm_pos_iff.2 h
    have := hu (‖u‖⁻¹ • u) (hB (by simp [norm_smul, hn.ne']))
    rw [inner_smul_left, real_inner_self_eq_norm_sq] at this
    simp only [conj_trivial] at this
    have e : ‖u‖⁻¹ * ‖u‖^2 = ‖u‖ := by field_simp
    linarith
  have hPc : IsCompact P := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : P = ⋂ k ∈ K, {u | ⟪k, u⟫ ≤ 1} := by ext; simp [hP]
      rw [this]
      exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const
    · exact (Metric.isBounded_closedBall (x := (0:E)) (r := 1)).subset
        fun u hu => by simpa using hP1 u hu
  set n := ‖F‖
  have hn : 0 ≤ n := norm_nonneg _
  obtain ⟨t1, ht1, H1⟩ := pert hK (fun x => ⟪x, F x⟫) (by fun_prop) (r^2) ((n*r)^2) (by positivity)
    (fun y hy => by
      have : ‖y‖ ≤ r := by simpa using hR hy
      gcongr) (fun y hy h => h1 y hy (by
        exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 h))
  obtain ⟨t2, ht2, H2⟩ := pert hPc (fun x => -⟪x, F x⟫) (by fun_prop) 1 (20*n^2) (by positivity)
    (fun y hy => by have := hP1 y hy; nlinarith [norm_nonneg y])
    (fun y hy h => by
      have : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
      linarith [h2 y hy this])
  set t := min (min t1 t2) (1 / (2 * (n + 1)))
  have ht : 0 < t := by positivity
  have htn : t * n ≤ 1/2 := by
    have : t ≤ 1 / (2 * (n + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨δ, hδ, H1⟩ := H1 t ht ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨δ', hδ', H2⟩ := H2 t ht ((min_le_left _ _).trans (min_le_right _ _))
  let S0 : E →ₗ[ℝ] E := LinearMap.id + t • (F : E →ₗ[ℝ] E)
  have hS0 : ∀ x, S0 x = x + t • F x := fun x => by simp [S0]
  have hFn : ∀ x, ‖F x‖ ≤ n * ‖x‖ := F.le_opNorm
  have hSn : ∀ x, ‖x‖ ≤ 2 * ‖S0 x‖ := by
    intro x
    have e : x = S0 x - t • F x := by rw [hS0]; abel
    have : ‖x‖ ≤ ‖S0 x‖ + ‖t • F x‖ := by
      calc ‖x‖ = ‖S0 x - t • F x‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht.le] at this
    have h3 : t * ‖F x‖ ≤ 1/2 * ‖x‖ := by
      calc t * ‖F x‖ ≤ t * (n * ‖x‖) := by gcongr; exact hFn x
        _ = (t * n) * ‖x‖ := by ring
        _ ≤ _ := by gcongr
    linarith
  have hinj : Function.Injective S0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hSn x
    rw [hx] at this
    simpa using this
  let S : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo S0 hinj
  have hS : ∀ x, S x = x + t • F x := fun x => by rw [← hS0]; rfl
  have hq : ∀ x, ‖x + t • F x‖^2 = ‖x‖^2 + 2 * t * ⟪x, F x⟫ + t^2 * ‖F x‖^2 := by
    intro x
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]; ring
  have hρ : r ≤ √(r^2 - δ) := by
    have key : ∀ x ∈ K, ‖S x‖^2 ≤ r^2 - δ := by
      intro x hx
      have hxr : ‖x‖ ≤ r := by simpa using hR hx
      rw [hS, hq]
      have : ‖F x‖^2 ≤ (n*r)^2 := by
        have := hFn x
        gcongr
        exact this.trans (by gcongr)
      nlinarith [H1 x hx, mul_le_mul_of_nonneg_left this (sq_nonneg t)]
    have hpos : 0 < r^2 - δ := by
      by_contra hneg
      -- some nonzero vector of `K`
      have hv := key (EuclideanSpace.single 0 1) (hB (by simp))
      have : ‖S (EuclideanSpace.single 0 1)‖ = 0 := by nlinarith [norm_nonneg (S (EuclideanSpace.single 0 1 : E))]
      have := (S.map_eq_zero_iff).1 (norm_eq_zero.1 this)
      have := congrArg (fun v : E => v 0) this
      simp at this
    apply hopt S _ (Real.sqrt_pos.2 hpos)
    · intro b hb
      refine ⟨S.symm b, ?_, by simp⟩
      by_contra hx
      obtain ⟨u, hu, hu1⟩ := sep hc hK.isClosed h0 hx
      set v := S.symm u with hv
      have huv : u = v + t • F v := by rw [← hS]; simp [hv]
      have hbx : b = S.symm b + t • F (S.symm b) := by rw [← hS]; simp
      have e : ⟪S.symm b, u⟫ = ⟪b, v⟫ := by
        conv_rhs => rw [hbx]
        conv_lhs => rw [huv]
        rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, hF]; simp
      have hu2 : ‖u‖ ≤ 1 := hP1 u hu
      have hv2 : ‖v‖ ≤ 2 := by
        have := hSn v
        rw [hS0, ← huv] at this; linarith
      have hv1 : ‖v‖ ≤ 1 := by
        have a1 := hq v
        rw [← huv] at a1
        have a2 : ⟪u, F u⟫ = ⟪v, F v⟫ + 2 * t * ‖F v‖^2 + t^2 * ⟪F v, F (F v)⟫ := by
          rw [huv]
          simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, conj_trivial]
          rw [← hF v (F v), real_inner_self_eq_norm_sq]; ring
        have a3 : ‖F v‖ ≤ 2 * n := (hFn v).trans (by nlinarith)
        have a4 : ⟪F v, F (F v)⟫ ≤ n * (2 * n)^2 := by
          calc _ ≤ ‖F v‖ * ‖F (F v)‖ := real_inner_le_norm _ _
            _ ≤ ‖F v‖ * (n * ‖F v‖) := by gcongr; exact hFn _
            _ = n * ‖F v‖^2 := by ring
            _ ≤ _ := by gcongr
        have a5 : ‖F v‖^2 ≤ (2*n)^2 := by gcongr
        have a6 := H2 u hu
        have a7 : t^3 * ⟪F v, F (F v)⟫ ≤ t^2 * (2 * n^2) := by
          calc t^3 * ⟪F v, F (F v)⟫ ≤ t^3 * (n * (2*n)^2) := by gcongr
            _ = t^2 * (4 * n^2 * (t * n)) := by ring
            _ ≤ t^2 * (4 * n^2 * (1/2)) := by gcongr
            _ = _ := by ring
        have a8 : t^2 * ‖F v‖^2 ≤ t^2 * (2*n)^2 := by gcongr
        have a9 : 0 ≤ t^2 * ‖F v‖^2 := by positivity
        have : ‖v‖^2 ≤ 1 := by
          have : ‖v‖^2 = ‖u‖^2 - 2*t*⟪u, F u⟫ + 3 * (t^2 * ‖F v‖^2) + 2 * (t^3 * ⟪F v, F (F v)⟫) := by
            rw [a2]; linarith
          nlinarith
        nlinarith [norm_nonneg v]
      have hb1 : ‖b‖ ≤ 1 := by simpa using hb
      have := real_inner_le_norm b v
      rw [← e] at this
      nlinarith [norm_nonneg b, norm_nonneg v]
    · rintro _ ⟨x, hx, rfl⟩
      simpa using Real.le_sqrt_of_sq_le (key x hx)
  have h3 : √(r^2 - δ) < r := by
    rw [Real.sqrt_lt' hr]; linarith
  linarith


/-- Attainment of the distance to the ball, by a linear map. -/
lemma attain {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    (hi : (interior K).Nonempty) {d : ℝ}
    (hd : d = sInf {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K) ∧
      ∀ k ∈ K, ∃ b, ‖b‖ ≤ l ∧ T b = k}) :
    0 < d ∧ ∃ S : E ≃ₗ[ℝ] E, Metric.closedBall (0:E) 1 ⊆ S '' K ∧
      S '' K ⊆ Metric.closedBall (0:E) d := by
  set Λ := {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K) ∧
      ∀ k ∈ K, ∃ b, ‖b‖ ≤ l ∧ T b = k} with hΛ
  have h0i : (0:E) ∈ interior K := by
    obtain ⟨x, hx⟩ := hi
    have hx' : -x ∈ K := hs x (interior_subset hx)
    have := hc.combo_interior_self_mem_interior hx hx' (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0:E)
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0i
  have hne : Λ.Nonempty := by
    refine ⟨max 1 ((ρ/2)⁻¹ * R), by positivity, (ρ/2) • ContinuousLinearMap.id ℝ E, ?_, ?_⟩
    · intro b hb
      apply interior_subset
      apply hρK
      simp only [smul_apply, ContinuousLinearMap.id_apply, mem_ball_zero_iff,
        norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      nlinarith
    · intro k hk
      refine ⟨(ρ/2)⁻¹ • k, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ‖k‖ ≤ R := by simpa using hR hk
        exact le_max_of_le_right (by gcongr)
      · simp only [smul_apply, ContinuousLinearMap.id_apply]
        rw [smul_inv_smul₀ (by positivity)]
  obtain ⟨l, -, hl, hlΛ⟩ := exists_seq_tendsto_sInf hne ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
  rw [← hd] at hl
  choose hlpos T hT1 hT2 using hlΛ
  have hRnn : 0 ≤ R := by
    have := hR (interior_subset h0i)
    simpa using this
  have hcomp : IsCompact {T : E →L[ℝ] E | ∀ b, ‖b‖ ≤ 1 → T b ∈ K} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : {T : E →L[ℝ] E | ∀ b, ‖b‖ ≤ 1 → T b ∈ K} =
          ⋂ b ∈ {b : E | ‖b‖ ≤ 1}, {T : E →L[ℝ] E | T b ∈ K} := by ext; simp
      rw [this]
      exact isClosed_biInter fun b _ => hK.isClosed.preimage (by fun_prop)
    · refine (Metric.isBounded_closedBall (x := (0:E →L[ℝ] E)) (r := R)).subset ?_
      intro T hT
      rw [mem_closedBall_zero_iff]
      apply ContinuousLinearMap.opNorm_le_of_unit_norm hRnn
      intro x hx
      simpa using hR (hT x hx.le)
  obtain ⟨T0, hT0, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := T) hT1
  have hl' := hl.comp hφ.tendsto_atTop
  have hd0 : 0 ≤ d := ge_of_tendsto' hl fun n => (hlpos n).le
  have hsurjK : ∀ k ∈ K, ∃ b, ‖b‖ ≤ d ∧ T0 b = k := by
    intro k hk
    choose b hb1 hb2 using fun n => hT2 n k hk
    obtain ⟨M, hM⟩ := hl'.bddAbove_range
    have hbm : ∀ n, b (φ n) ∈ Metric.closedBall (0:E) M := fun n => by
      rw [mem_closedBall_zero_iff]
      exact (hb1 _).trans (hM ⟨n, rfl⟩)
    obtain ⟨b0, -, ψ, hψ, hb⟩ := (isCompact_closedBall (0:E) M).tendsto_subseq hbm
    refine ⟨b0, le_of_tendsto_of_tendsto' hb.norm (hl'.comp hψ.tendsto_atTop)
      fun n => hb1 _, ?_⟩
    have h1 : Tendsto (fun n => T (φ (ψ n)) (b (φ (ψ n)))) atTop (𝓝 (T0 b0)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto (T0, b0)).comp
        (Filter.Tendsto.prodMk_nhds (hlim.comp hψ.tendsto_atTop) hb)
    have h2 : (fun n => T (φ (ψ n)) (b (φ (ψ n)))) = fun _ => k := by ext1 n; rw [hb2]
    rw [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hsurj : Function.Surjective (T0 : E →ₗ[ℝ] E) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨0, interior_mono ?_ h0i⟩
    intro k hk
    obtain ⟨b, -, hb⟩ := hsurjK k hk
    exact ⟨b, hb⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  let S := LinearEquiv.ofBijective (T0 : E →ₗ[ℝ] E) ⟨hinj, hsurj⟩
  have hS : ∀ x, S x = T0 x := fun x => rfl
  refine ⟨?_, S.symm, ?_, ?_⟩
  · rcases hd0.lt_or_eq with h | h
    · exact h
    exfalso
    have hx : (ρ/2) • (EuclideanSpace.single 0 1 : E) ∈ K := by
      apply interior_subset; apply hρK
      simp [norm_smul, abs_of_pos hρ]; linarith
    obtain ⟨b, hb, hb2⟩ := hsurjK _ hx
    rw [← h] at hb
    have : b = 0 := by simpa using hb
    rw [this, map_zero] at hb2
    have := congrArg (fun v : E => v 0) hb2
    simp at this
    linarith
  · intro b hb
    exact ⟨T0 b, hT0 b (by simpa using hb), by rw [← hS]; simp⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hsurjK k hk
    rw [← hS]; simpa using hb

/-- Caratheodory with a fixed number of points. -/
lemma cara {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (hn : Module.finrank ℝ V + 1 ≤ n) {s : Set V} {m : V} (hm : m ∈ convexHull ℝ s) :
    ∃ (w : Fin n → ℝ) (z : Fin n → V), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧
      ∑ i, w i • z i = m := by
  classical
  have hne : s.Nonempty := convexHull_nonempty_iff.1 ⟨m, hm⟩
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hm
  have hcard : Fintype.card ι ≤ Fintype.card (Fin n) := by
    simpa using hai.card_le_finrank_succ.trans ((Nat.succ_le_succ (Submodule.finrank_le _)).trans hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have key : ∀ {W : Type} [AddCommMonoid W] (f : ι → W) (g : Fin n → W),
      (∀ i, g (e i) = f i) → (∀ j, j ∉ Set.range e → g j = 0) → ∑ j, g j = ∑ i, f i := by
    intro W _ f g h1 h2
    exact (Finset.sum_of_injOn e e.injective.injOn (by simp) (by
      intro j _ hj; exact h2 j (by simpa using hj)) (fun i _ => (h1 i).symm)).symm
  have he := e.injective
  refine ⟨Function.extend e w 0, Function.extend e z (fun _ => s0), ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply]; exact (hw i).le
    · rw [Function.extend_apply' _ _ _ h]; simp
  · rw [← hw1]
    apply key
    · intro i; rw [he.extend_apply]
    · intro j hj; rw [Function.extend_apply' _ _ _ hj]; rfl
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h; rw [he.extend_apply]; exact hz ⟨i, rfl⟩
    · rw [Function.extend_apply' _ _ _ h]; exact hs0
  · rw [← hwz]
    apply key
    · intro i; rw [he.extend_apply, he.extend_apply]
    · intro j hj; rw [Function.extend_apply' _ _ _ hj]; simp

lemma hull_compact {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  set n := Module.finrank ℝ V + 1 with hn
  have h1 : IsCompact ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi fun _ : Fin n => s)) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hs)
  have h2 : convexHull ℝ s = (fun p : (Fin n → ℝ) × (Fin n → V) => ∑ i, p.1 i • p.2 i) ''
      ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi fun _ : Fin n => s)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨w, z, hw, hw1, hz, h⟩ := cara hn.ge hm
      exact ⟨(w, z), ⟨⟨hw, hw1⟩, fun i _ => hz i⟩, h⟩
    · rintro ⟨⟨w, z⟩, ⟨⟨hw, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw i) hw1
        fun i _ => subset_convexHull ℝ s (hz i trivial)
  rw [h2]
  exact h1.image (by fun_prop)

/-- the rank one matrix `x xᵀ` -/
def q (x : E) : Fin 3 → Fin 3 → ℝ := fun i j => x i * x j

lemma q_cont : Continuous q := by unfold q; fun_prop

/-- Optimality certificate (Ader): weights and contact points. -/
structure Cert (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) :
    Prop where
  lam0 : ∀ i, 0 ≤ lam i
  mu0 : ∀ i, 0 ≤ mu i
  lam1 : ∑ i, lam i = 1
  mu1 : ∑ i, mu i = 1
  hu : ∀ i, ‖u i‖ = 1
  hx : ∀ i, ‖x i‖ = r
  hux : ∀ i j, |⟪x j, u i⟫| ≤ 1
  dec : ∀ a b, ∑ j, mu j * (x j a * x j b) = r^2 * ∑ i, lam i * (u i a * u i b)

lemma exists_cert {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hs : ∀ x ∈ K, -x ∈ K)
    {r : ℝ} (hr : 0 < r)
    (hB : Metric.closedBall (0:E) 1 ⊆ K) (hR : K ⊆ Metric.closedBall (0:E) r)
    (hopt : ∀ (S : E ≃ₗ[ℝ] E) (ρ : ℝ), 0 < ρ → Metric.closedBall (0:E) 1 ⊆ S '' K →
      S '' K ⊆ Metric.closedBall (0:E) ρ → r ≤ ρ) :
    ∃ lam u mu x, Cert r lam u mu x ∧ (∀ j, x j ∈ K) ∧ ∀ i, ∀ k ∈ K, ⟪k, u i⟫ ≤ 1 := by
  set X := {x ∈ K | ‖x‖ = r} with hX
  set U := {u : E | (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧ ‖u‖ = 1} with hU
  have hXc : IsCompact X := hK.inter_right (isClosed_eq continuous_norm continuous_const)
  have hUc : IsCompact U := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : U = (⋂ k ∈ K, {u | ⟪k, u⟫ ≤ 1}) ∩ {u | ‖u‖ = 1} := by ext; simp [hU]
      rw [this]
      exact (isClosed_biInter fun k _ => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0:E)) (r := 1)).subset
        fun u hu => by simpa using hu.2.le
  set C1 := convexHull ℝ ((fun x => (r^2)⁻¹ • q x) '' X)
  set C2 := convexHull ℝ (q '' U)
  by_cases hdis : Disjoint C1 C2
  · exfalso
    have c1 : IsCompact C1 := hull_compact (hXc.image (q_cont.const_smul (r^2)⁻¹))
    have c2 : IsCompact C2 := hull_compact (hUc.image q_cont)
    obtain ⟨f, a, b, h1, hab, h2⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull _ _) c1 (convex_convexHull _ _) c2.isClosed hdis
    let e : Fin 3 → Fin 3 → (Fin 3 → Fin 3 → ℝ) := fun i j => Pi.single i (Pi.single j 1)
    have hf : ∀ x, f (q x) = ∑ i, ∑ j, x i * x j * f (e i j) := by
      intro x
      have : q x = ∑ i, ∑ j, (x i * x j) • e i j := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [q, e, Fin.sum_univ_three]
      rw [this]; simp
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => (f (e i j) + f (e j i)) / 2 - if i = j then a else 0
    have hAs : ∀ i j, A i j = A j i := fun i j => by
      simp only [A, eq_comm (a := i) (b := j)]; ring
    let F : E →L[ℝ] E := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    have hFa : ∀ x i, F x i = ∑ j, A i j * x j := by
      intro x i; simp [F, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hFq : ∀ x, ⟪x, F x⟫ = f (q x) - a * ‖x‖^2 := by
      intro x
      rw [← real_inner_self_eq_norm_sq, inner3, inner3, hf]
      simp only [hFa, Fin.sum_univ_three, A]
      simp; ring
    refine no_improve hK hc hr hB hR hopt F ?_ ?_ ?_
    · intro x y
      rw [inner3, inner3]
      simp only [hFa, Fin.sum_univ_three]
      rw [hAs 1 0, hAs 2 0, hAs 2 1]; ring
    · intro x hx hxr
      have := h1 _ (subset_convexHull ℝ _ ⟨x, ⟨hx, hxr⟩, rfl⟩)
      simp only [map_smul, smul_eq_mul] at this
      rw [inv_mul_lt_iff₀ (by positivity)] at this
      rw [hFq, hxr]; linarith
    · intro u hu hu1
      have := h2 _ (subset_convexHull ℝ _ ⟨u, ⟨hu, hu1⟩, rfl⟩)
      rw [hFq, hu1]; linarith
  · obtain ⟨m, hm1, hm2⟩ := Set.not_disjoint_iff.1 hdis
    have hfr : Module.finrank ℝ (Fin 3 → Fin 3 → ℝ) + 1 ≤ 10 := by
      simp [Module.finrank_pi_fintype]
    obtain ⟨mu, z, hmu0, hmu1, hz, hmz⟩ := cara hfr hm1
    obtain ⟨lam, y, hlam0, hlam1, hy, hly⟩ := cara hfr hm2
    choose x hx hxz using hz
    choose u hu huy using hy
    refine ⟨lam, u, mu, x, ⟨hlam0, hmu0, hlam1, hmu1, fun i => (hu i).2, fun i => (hx i).2,
      ?_, ?_⟩, fun j => (hx j).1, fun i => (hu i).1⟩
    · intro i j
      rw [abs_le]
      have := (hu i).1 _ (hs _ (hx j).1)
      rw [inner_neg_left] at this
      exact ⟨by linarith, (hu i).1 _ (hx j).1⟩
    · intro a b
      have e1 := congrFun (congrFun hmz a) b
      have e2 := congrFun (congrFun hly a) b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hxz, ← huy, q] at e1 e2
      rw [e2, ← e1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp

end Swarm
