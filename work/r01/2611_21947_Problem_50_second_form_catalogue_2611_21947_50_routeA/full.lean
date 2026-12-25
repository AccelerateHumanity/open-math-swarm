import Mathlib
open scoped RealInnerProductSpace
open Filter Topology
namespace Swarm

/-- Euclidean three-space `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop := Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `K` is centrally symmetric about some center `c`. -/
def IsCentrallySymmetric (K : Set E) : Prop := ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach-Mazur distance `d_BM(C, D)` (Definition 1 of the source): the infimum of the ratios
`l > 0` such that `D ⊆ a(C) ⊆ h(D)` for an (invertible) affine transformation `a` and
a homothety `h` of ratio `l` (with arbitrary center `z`). -/
noncomputable def bmDist (C D : Set E) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E ≃ᵃ[ℝ] E) (z : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety z l '' D}

/-- The cube `B_∞³`, the unit ball of the maximum norm. -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}

/-- The octahedron `B_1³`, the unit ball of the `ℓ₁` norm. -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

/-- Problem 50 of arXiv:2611.21947 (three-dimensional stability of the maximal distance to the
Euclidean ball), in its strongest (linear) form: there is a constant `C` such that for every
centrally symmetric convex body `K` in `ℝ³` and every `ε > 0`, if `d_BM(K, B) ≥ √3 - ε` then
`min {d_BM(K, B_1³), d_BM(K, B_∞³)} - 1 ≤ C ε`. -/
def Statement : Prop :=
  ∃ C > 0, ∀ ε > 0, ∀ K : Set E, IsConvexBody K → IsCentrallySymmetric K →
    √3 - ε ≤ bmDist K (Metric.closedBall 0 1) →
      min (bmDist K octahedron) (bmDist K cube) - 1 ≤ C * ε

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


lemma quad (mu : Fin 10 → ℝ) (x : Fin 10 → E) (v w : E) :
    ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * w b * ∑ j, mu j * (x j a * x j b) := by
  simp only [Fin.sum_univ_three (M := ℝ), inner3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

section cert
variable {r : ℝ} {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E}

/-- the common matrix -/
def NN (lam : Fin 10 → ℝ) (u : Fin 10 → E) (a b : Fin 3) : ℝ := ∑ i, lam i * (u i a * u i b)

lemma NN_tr (h : Cert r lam u mu x) : NN lam u 0 0 + NN lam u 1 1 + NN lam u 2 2 = 1 := by
  rw [← h.lam1]
  simp only [NN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hu]; norm_num
  rw [inner3] at this
  linear_combination lam i * this

lemma energy (h : Cert r lam u mu x) :
    ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 = r^2 * ∑ a : Fin 3, ∑ b : Fin 3, NN lam u a b ^2 := by
  have e : ∀ i, ∑ j, mu j * ⟪x j, u i⟫^2 =
      ∑ a : Fin 3, ∑ b : Fin 3, u i a * u i b * (r^2 * NN lam u a b) := by
    intro i
    have := quad mu x (u i) (u i)
    simp only [h.dec] at this
    simpa only [sq, NN] using this
  simp only [e]
  have e2 : ∀ a b, NN lam u a b ^ 2 = NN lam u a b * ∑ i, lam i * (u i a * u i b) := by
    intro a b; rw [sq]; rfl
  simp only [e2]
  generalize NN lam u = N
  simp only [Fin.sum_univ_three (M := ℝ), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma energy_le (h : Cert r lam u mu x) : r^2 / 3 ≤ ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 := by
  rw [energy h]
  have := NN_tr h
  simp only [Fin.sum_univ_three]
  have : 1/3 ≤ NN lam u 0 0 ^2 + NN lam u 1 1^2 + NN lam u 2 2^2 := by
    nlinarith [sq_nonneg (NN lam u 0 0 - NN lam u 1 1), sq_nonneg (NN lam u 0 0 - NN lam u 2 2),
      sq_nonneg (NN lam u 1 1 - NN lam u 2 2)]
  have h2 : 1/3 ≤ NN lam u 0 0 ^ 2 + NN lam u 0 1 ^ 2 + NN lam u 0 2 ^ 2 +
      (NN lam u 1 0 ^ 2 + NN lam u 1 1 ^ 2 + NN lam u 1 2 ^ 2) +
      (NN lam u 2 0 ^ 2 + NN lam u 2 1 ^ 2 + NN lam u 2 2 ^ 2) := by
    linarith [sq_nonneg (NN lam u 0 1), sq_nonneg (NN lam u 0 2),
      sq_nonneg (NN lam u 1 0), sq_nonneg (NN lam u 1 2), sq_nonneg (NN lam u 2 0),
      sq_nonneg (NN lam u 2 1)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  linarith

lemma sq_le (h : Cert r lam u mu x) (i j) : ⟪x j, u i⟫^2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.hux i j)

lemma pair_le (h : Cert r lam u mu x) (i j) :
    lam i * (mu j * (1 - ⟪x j, u i⟫^2)) ≤ 1 - r^2/3 := by
  have h1 := energy_le h
  have h2 : ∑ i, lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) =
      1 - ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.mu1, h.lam1]
  have nn : ∀ i j, 0 ≤ mu j * (1 - ⟪x j, u i⟫^2) := fun i j =>
    mul_nonneg (h.mu0 j) (by linarith [sq_le h i j])
  have h3 : mu j * (1 - ⟪x j, u i⟫^2) ≤ ∑ j, mu j * (1 - ⟪x j, u i⟫^2) :=
    Finset.single_le_sum (f := fun j => mu j * (1 - ⟪x j, u i⟫^2)) (fun j _ => nn i j)
      (Finset.mem_univ j)
  have h4 : lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) ≤
      ∑ i, lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) :=
    Finset.single_le_sum (f := fun i => lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2))
      (fun i _ => mul_nonneg (h.lam0 i) (Finset.sum_nonneg fun j _ => nn i j)) (Finset.mem_univ i)
  have h5 := mul_le_mul_of_nonneg_left h3 (h.lam0 i)
  linarith

lemma rad_nonneg (h : Cert r lam u mu x) : 0 ≤ r := by rw [← h.hx 0]; exact norm_nonneg _

lemma rad_sq_le (h : Cert r lam u mu x) : r^2 ≤ 3 := by
  have h2 : ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 ≤ 1 := by
    calc _ ≤ ∑ i, lam i * ∑ j, mu j * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sq_le h i j) (h.mu0 j)) (h.lam0 i)
      _ = 1 := by simp [h.mu1, h.lam1]
  linarith [energy_le h]

lemma exact_id (h : Cert r lam u mu x) (hr : r^2 = 3) (a b : Fin 3) :
    NN lam u a b = if a = b then 1/3 else 0 := by
  have h2 : ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 ≤ 1 := by
    calc _ ≤ ∑ i, lam i * ∑ j, mu j * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sq_le h i j) (h.mu0 j)) (h.lam0 i)
      _ = 1 := by simp [h.mu1, h.lam1]
  rw [energy h, hr] at h2
  have ht := NN_tr h
  have h3 : ∑ a : Fin 3, ∑ b : Fin 3, (NN lam u a b - if a = b then 1/3 else 0)^2 ≤ 0 := by
    simp only [Fin.sum_univ_three] at h2 ⊢
    simp
    nlinarith
  have h4 := Finset.single_le_sum
    (f := fun a => ∑ b : Fin 3, (NN lam u a b - if a = b then 1/3 else 0)^2)
    (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h5 := Finset.single_le_sum
    (f := fun b => (NN lam u a b - if a = b then 1/3 else 0)^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ b)
  have h6 : (NN lam u a b - if a = b then 1/3 else 0)^2 ≤ 0 := by
    linarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))
  linarith

lemma exact_lam (h : Cert r lam u mu x) (hr : r^2 = 3) (v w : E) :
    ∑ i, lam i * (⟪u i, v⟫ * ⟪u i, w⟫) = 1/3 * ⟪v, w⟫ := by
  have e := exact_id h hr
  unfold NN at e
  rw [quad]; simp only [e]
  rw [inner3]; simp [Fin.sum_univ_three]; ring

lemma exact_mu (h : Cert r lam u mu x) (hr : r^2 = 3) (v w : E) :
    ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) = 1 * ⟪v, w⟫ := by
  have e := exact_id h hr
  unfold NN at e
  rw [quad]; simp only [h.dec, e, hr]
  rw [inner3]; simp [Fin.sum_univ_three]
end cert

/-- All eight sign patterns (up to a global sign) occur among heavy `x`,
with respect to three heavy `u`. -/
def Pat (c : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) : Prop :=
  ∃ i : Fin 3 → Fin 10, (∀ k, c < lam (i k)) ∧ ∀ p : Fin 3 → Bool, ∃ j, c < mu j ∧
    ((∀ k, 0 < sg (p k) * ⟪x j, u (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x j, u (i k)⟫)))

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma pm {a : ℝ} (h : a^2 = 1) : a = 1 ∨ a = -1 := by
  have : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma li_ne (w : Fin 3 → E) (h : LinearIndependent ℝ w) (a b : Fin 3) (hab : a ≠ b) (s t : ℝ)
    (hs : s ≠ 0) : s • w a + t • w b ≠ 0 := by
  intro h0
  have := Fintype.linearIndependent_iff.1 h (Pi.single a s + Pi.single b t)
    (by simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, h0]) a
  simp [hab] at this
  exact hs this

/-- Either all patterns occur, or three heavy `x` are pairwise orthogonal. -/
lemma dichotomy {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E} {κ : ℝ}
    (hκ : 0 < κ) (hspan : ∀ a : E, (∀ i, 0 < lam i → ⟪u i, a⟫ = 0) → a = 0)
    (hmu0 : ∀ j, 0 ≤ mu j)
    (hmu : ∀ v w : E, ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) = κ * ⟪v, w⟫)
    (hs : ∀ i j, 0 < lam i → 0 < mu j → ⟪x j, u i⟫^2 = 1) :
    Pat 0 lam u mu x ∨ ∃ j : Fin 3 → Fin 10, (∀ k, 0 < mu (j k)) ∧
      ∀ k l, k ≠ l → ⟪x (j k), x (j l)⟫ = 0 := by
  -- three independent heavy `u`
  obtain ⟨i, hi, hli⟩ : ∃ i : Fin 3 → Fin 10, (∀ k, 0 < lam (i k)) ∧
      LinearIndependent ℝ (fun k => u (i k)) := by
    have htop : Submodule.span ℝ (u '' {i | 0 < lam i}) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro a ha
      apply hspan
      intro i hi
      exact (Submodule.mem_orthogonal _ _).1 ha _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    obtain ⟨f, hf, -, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (u '' {i | 0 < lam i})
    have h3 : Module.finrank ℝ (Submodule.span ℝ (u '' {i | 0 < lam i})) = 3 := by
      rw [htop]; simp
    choose g hg hgu using hf
    refine ⟨fun k => g (Fin.cast h3.symm k), fun k => hg _, ?_⟩
    have := hl.comp (Fin.cast h3.symm) (Fin.cast_injective _)
    convert this using 1
    ext1 k; exact hgu _
  by_cases hP : ∀ p : Fin 3 → Bool, ∃ j, 0 < mu j ∧
    ((∀ k, 0 < sg (p k) * ⟪x j, u (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x j, u (i k)⟫)))
  · exact Or.inl ⟨i, hi, hP⟩
  right
  push Not at hP
  obtain ⟨p, hp⟩ := hP
  let v : Fin 3 → E := fun k => sg (p k) • u (i k)
  have hvs : ∀ k j, 0 < mu j → ⟪x j, v k⟫ = 1 ∨ ⟪x j, v k⟫ = -1 := by
    intro k j hj
    apply pm
    simp only [v, inner_smul_right]
    rw [mul_pow, hs _ _ (hi k) hj, sq, sg_sq]; norm_num
  have hvspan : ∀ a : E, (∀ k, ⟪v k, a⟫ = 0) → a = 0 := by
    intro a ha
    have hb : Submodule.span ℝ (Set.range fun k => u (i k)) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    have : a ∈ (Submodule.span ℝ (Set.range fun k => u (i k)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        have h1 := ha k
        simp only [v, inner_smul_left, conj_trivial] at h1
        have h2 := sg_sq (p k)
        calc ⟪u (i k), a⟫ = sg (p k) * (sg (p k) * ⟪u (i k), a⟫) := by rw [← mul_assoc, h2, one_mul]
          _ = 0 := by rw [h1, mul_zero]
      | zero => simp
      | add a b _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul c a _ h1 => rw [inner_smul_left, h1, mul_zero]
    rw [hb] at this
    simpa using this
  -- the pattern of a heavy x has exactly one deviating sign
  have hpat : ∀ j, 0 < mu j →
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ ≠ 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ = 0) ∨
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ ≠ 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ = 0) ∨
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ ≠ 0) := by
    intro j hj
    obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hp j hj
    have e : ∀ k, sg (p k) * ⟪x j, u (i k)⟫ = ⟪x j, v k⟫ := fun k => by
      simp only [v, inner_smul_right]
    rw [e] at h1 h2
    have a0 := hvs 0 j hj
    have a1 := hvs 1 j hj
    have a2 := hvs 2 j hj
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
      simp only [a0, a1, a2] <;> norm_num <;>
      fin_cases k1 <;> fin_cases k2 <;> simp at h1 h2 <;> linarith
  let z : Fin 3 → E := ![v 1 + v 2, v 0 + v 2, v 0 + v 1]
  have z0 : z 0 = v 1 + v 2 := rfl
  have z1 : z 1 = v 0 + v 2 := rfl
  have z2 : z 2 = v 0 + v 1 := rfl
  have hz : ∀ j, 0 < mu j → ∀ k l, k ≠ l → ⟪x j, z k⟫ * ⟪x j, z l⟫ = 0 := by
    intro j hj k l hkl
    have := hpat j hj
    fin_cases k <;> fin_cases l <;> simp at hkl <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, inner_add_right] <;>
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  have hzo : ∀ k l, k ≠ l → ⟪z k, z l⟫ = 0 := by
    intro k l hkl
    have h1 := hmu (z k) (z l)
    rw [Finset.sum_eq_zero] at h1
    · have := h1.symm
      simpa [hκ.ne'] using this
    · intro j _
      rcases (hmu0 j).lt_or_eq with h | h
      · rw [hz j h k l hkl, mul_zero]
      · rw [← h, zero_mul]
  have hzspan : ∀ a : E, (∀ k, ⟪z k, a⟫ = 0) → a = 0 := by
    intro a ha
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    rw [z0, inner_add_left] at h0
    rw [z1, inner_add_left] at h1
    rw [z2, inner_add_left] at h2
    apply hvspan
    intro k
    fin_cases k <;> simp <;> linarith
  have hzne : ∀ k, z k ≠ 0 := by
    intro k hk
    -- then the two other `z` cannot span
    have hv0 : ∀ a b : Fin 3, a ≠ b → v a + v b ≠ 0 := by
      intro a b hab h
      refine li_ne _ hli a b hab (sg (p a)) (sg (p b)) ?_ h
      intro h1
      have := sg_sq (p a)
      rw [h1] at this; norm_num at this
    fin_cases k
    · exact hv0 1 2 (by decide) hk
    · exact hv0 0 2 (by decide) hk
    · exact hv0 0 1 (by decide) hk
  -- a heavy x not orthogonal to z k
  have hex : ∀ k, ∃ j, 0 < mu j ∧ ⟪x j, z k⟫ ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have h1 := hmu (z k) (z k)
    rw [Finset.sum_eq_zero] at h1
    · have h2 : ⟪z k, z k⟫ = 0 := by
        have := h1.symm
        simpa [hκ.ne'] using this
      exact hzne k (inner_self_eq_zero.1 h2)
    · intro j _
      rcases (hmu0 j).lt_or_eq with h | h
      · rw [hcon j h]; simp
      · rw [← h, zero_mul]
  choose j hj hjz using hex
  have hoth : ∀ k l, l ≠ k → ⟪x (j k), z l⟫ = 0 := by
    intro k l hkl
    rcases mul_eq_zero.1 (hz (j k) (hj k) l k hkl) with h | h
    · exact h
    · exact absurd h (hjz k)
  have hcol : ∀ k, x (j k) = (⟪x (j k), z k⟫ / ⟪z k, z k⟫) • z k := by
    intro k
    rw [← sub_eq_zero]
    apply hzspan
    intro l
    rw [inner_sub_right, inner_smul_right, real_inner_comm]
    by_cases h : l = k
    · subst h
      have : ⟪z l, z l⟫ ≠ 0 := fun h => hzne l (inner_self_eq_zero.1 h)
      field_simp; ring
    · rw [hoth k l h, hzo l k h]; simp
  refine ⟨j, hj, fun k l hkl => ?_⟩
  rw [hcol k, hcol l, inner_smul_left, inner_smul_right, hzo k l hkl]; simp

/-- Equality case at the level of certificates. -/
lemma exact_pat {r : ℝ} {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E}
    (h : Cert r lam u mu x) (hr : r^2 = 3) : Pat 0 lam u mu x ∨ Pat 0 mu x lam u := by
  have hs : ∀ i j, 0 < lam i → 0 < mu j → ⟪x j, u i⟫^2 = 1 := by
    intro i j hi hj
    have h1 := pair_le h i j
    rw [hr] at h1
    have h2 := sq_le h i j
    by_contra hne
    have : 0 < 1 - ⟪x j, u i⟫^2 := by
      rcases h2.lt_or_eq with h3 | h3
      · linarith
      · exact absurd h3 hne
    have := mul_pos hi (mul_pos hj this)
    linarith
  have span_of : ∀ {κ : ℝ} (w : Fin 10 → ℝ) (y : Fin 10 → E), 0 < κ → (∀ j, 0 ≤ w j) →
      (∀ v v' : E, ∑ j, w j * (⟪y j, v⟫ * ⟪y j, v'⟫) = κ * ⟪v, v'⟫) →
      ∀ a : E, (∀ i, 0 < w i → ⟪y i, a⟫ = 0) → a = 0 := by
    intro κ w y hκ hw hd a ha
    have h1 := hd a a
    rw [Finset.sum_eq_zero] at h1
    · have : ⟪a, a⟫ = 0 := by
        have := h1.symm
        simpa [hκ.ne'] using this
      exact inner_self_eq_zero.1 this
    · intro j _
      rcases (hw j).lt_or_eq with h | h
      · rw [ha j h]; simp
      · rw [← h, zero_mul]
  have su := span_of lam u (by norm_num) h.lam0 (exact_lam h hr)
  have sx := span_of mu x (by norm_num) h.mu0 (exact_mu h hr)
  rcases dichotomy (by norm_num) su h.mu0 (exact_mu h hr) hs with h1 | ⟨j, hj, hjo⟩
  · exact Or.inl h1
  rcases dichotomy (lam := mu) (u := x) (mu := lam) (x := u) (by norm_num) sx h.lam0
    (exact_lam h hr) (fun i j hi hj => by rw [real_inner_comm]; exact hs j i hj hi) with
    h1 | ⟨i, hi, hio⟩
  · exact Or.inr h1
  exfalso
  have hon : Orthonormal ℝ (fun k => u (i k)) := ⟨fun k => h.hu _, fun k l hkl => hio k l hkl⟩
  let b : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hon (by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hb : ∀ k, b k = u (i k) := fun k => by simp [b]
  have h1 := b.sum_inner_mul_inner (x (j 0)) (x (j 1))
  rw [hjo 0 1 (by decide)] at h1
  simp only [Fin.sum_univ_three, hb] at h1
  have key : ∀ k, ⟪x (j 0), u (i k)⟫ * ⟪u (i k), x (j 1)⟫ = 1 ∨
      ⟪x (j 0), u (i k)⟫ * ⟪u (i k), x (j 1)⟫ = -1 := by
    intro k
    apply pm
    rw [mul_pow, hs _ _ (hi k) (hj 0), real_inner_comm, hs _ _ (hi k) (hj 1)]; norm_num
  rcases key 0 with h0 | h0 <;> rcases key 1 with h2 | h2 <;> rcases key 2 with h3 | h3 <;>
    rw [h0, h2, h3] at h1 <;> norm_num at h1

lemma pat_ev {lam : ℕ → Fin 10 → ℝ} {u : ℕ → Fin 10 → E} {mu : ℕ → Fin 10 → ℝ}
    {x : ℕ → Fin 10 → E} {lam0 : Fin 10 → ℝ} {u0 : Fin 10 → E} {mu0 : Fin 10 → ℝ}
    {x0 : Fin 10 → E} {δ : ℕ → ℝ} (h1 : Tendsto lam atTop (𝓝 lam0)) (h2 : Tendsto u atTop (𝓝 u0))
    (h3 : Tendsto mu atTop (𝓝 mu0)) (h4 : Tendsto x atTop (𝓝 x0)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : Pat 0 lam0 u0 mu0 x0) : ∀ᶠ n in atTop, Pat (δ n) (lam n) (u n) (mu n) (x n) := by
  rw [tendsto_pi_nhds] at h1 h2 h3 h4
  obtain ⟨i, hi, hp⟩ := h
  have e1 : ∀ᶠ n in atTop, ∀ k, δ n < lam n (i k) :=
    eventually_all.2 fun k => hδ.eventually_lt (h1 _) (hi k)
  have e2 : ∀ᶠ n in atTop, ∀ p : Fin 3 → Bool, ∃ j, δ n < mu n j ∧
    ((∀ k, 0 < sg (p k) * ⟪x n j, u n (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x n j, u n (i k)⟫))) := by
    refine eventually_all.2 fun p => ?_
    obtain ⟨j, hj, hpj⟩ := hp p
    have e3 := hδ.eventually_lt (h3 j) hj
    have t : ∀ k, Tendsto (fun n => sg (p k) * ⟪x n j, u n (i k)⟫) atTop
        (𝓝 (sg (p k) * ⟪x0 j, u0 (i k)⟫)) := fun k => ((h4 j).inner (h2 _)).const_mul _
    rcases hpj with hpj | hpj
    · have e4 : ∀ᶠ n in atTop, ∀ k, 0 < sg (p k) * ⟪x n j, u n (i k)⟫ :=
        eventually_all.2 fun k => (t k).eventually_const_lt (hpj k)
      filter_upwards [e3, e4] with n a b using ⟨j, a, Or.inl b⟩
    · have e4 : ∀ᶠ n in atTop, ∀ k, 0 < -(sg (p k) * ⟪x n j, u n (i k)⟫) :=
        eventually_all.2 fun k => (t k).neg.eventually_const_lt (hpj k)
      filter_upwards [e3, e4] with n a b using ⟨j, a, Or.inr b⟩
  filter_upwards [e1, e2] with n a b using ⟨i, a, b⟩

/-- The space of tuples. -/
abbrev PP := ℝ × (Fin 10 → ℝ) × (Fin 10 → E) × (Fin 10 → ℝ) × (Fin 10 → E)

/-- Compactness: near-extremal certificates carry a full sign pattern on heavy points. -/
lemma near_pat : ∃ c > 0, ∀ (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ)
    (x : Fin 10 → E), Cert r lam u mu x → √3 - c ≤ r → Pat c lam u mu x ∨ Pat c mu x lam u := by
  by_contra hcon
  push Not at hcon
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r lam u mu x hC hr h1 h2 using fun n : ℕ => hcon (δ n) (by positivity)
  let y : ℕ → PP := fun n => (r n, lam n, u n, mu n, x n)
  have w1 : ∀ (w : Fin 10 → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ i, w i ≤ 1 := by
    intro w hw hs i
    rw [← hs]; exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i)
  have hr2 : ∀ n, r n ≤ √3 := fun n => Real.le_sqrt_of_sq_le (rad_sq_le (hC n))
  have hy : ∀ n, y n ∈ (Set.Icc 0 √3 ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 1) ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 √3) : Set PP) := by
    intro n
    have h := hC n
    refine ⟨⟨rad_nonneg h, hr2 n⟩, fun i _ => ⟨h.lam0 i, w1 _ h.lam0 h.lam1 i⟩, fun i _ => ?_,
      fun i _ => ⟨h.mu0 i, w1 _ h.mu0 h.mu1 i⟩, fun i _ => ?_⟩
    · simp [y, h.hu]
    · simpa [y, h.hx] using hr2 n
  have hcomp : IsCompact (Set.Icc 0 √3 ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 1) ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 √3) : Set PP) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _))))
  obtain ⟨⟨r0, lam0, u0, mu0, x0⟩, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hy
  have hcl : IsClosed {p : PP | Cert p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
    have : {p : PP | Cert p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} =
        {p : PP | ∀ i, 0 ≤ p.2.1 i} ∩ {p | ∀ i, 0 ≤ p.2.2.2.1 i} ∩ {p | ∑ i, p.2.1 i = 1} ∩
        {p | ∑ i, p.2.2.2.1 i = 1} ∩ {p | ∀ i, ‖p.2.2.1 i‖ = 1} ∩ {p | ∀ i, ‖p.2.2.2.2 i‖ = p.1} ∩
        {p | ∀ i j, |⟪p.2.2.2.2 j, p.2.2.1 i⟫| ≤ 1} ∩
        {p | ∀ a b, ∑ j, p.2.2.2.1 j * (p.2.2.2.2 j a * p.2.2.2.2 j b) =
          p.1^2 * ∑ i, p.2.1 i * (p.2.2.1 i a * p.2.2.1 i b)} := by
      ext p
      constructor
      · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩
      · rintro ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩; exact ⟨a, b, c, d, e, f, g, h⟩
    rw [this]
    simp only [Set.ofPred_forall]
    refine ((((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  have hC0 : Cert r0 lam0 u0 mu0 x0 := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hC (φ n))
  have t1 := (continuous_fst.tendsto _).comp hlim
  have t2 := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have t3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have t4 := ((continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).tendsto _).comp hlim
  have t5 := ((continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).tendsto _).comp hlim
  have hδ' := hδ.comp hφ.tendsto_atTop
  have hr0 : r0 = √3 := by
    apply le_antisymm (Real.le_sqrt_of_sq_le (rad_sq_le hC0))
    have : Tendsto (fun n => √3 - δ (φ n)) atTop (𝓝 (√3 - 0)) := tendsto_const_nhds.sub hδ'
    rw [sub_zero] at this
    exact le_of_tendsto_of_tendsto' this t1 fun n => hr (φ n)
  rcases exact_pat hC0 (by rw [hr0]; norm_num) with h | h
  · obtain ⟨n, hn⟩ := (pat_ev t2 t3 t4 t5 hδ' h).exists
    exact h1 _ hn
  · obtain ⟨n, hn⟩ := (pat_ev t4 t5 t2 t3 hδ' h).exists
    exact h2 _ hn


lemma sg_abs (t : ℝ) : ∃ b, sg b * t = |t| := by
  rcases le_total 0 t with h | h
  · exact ⟨true, by simp [sg, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sg, abs_of_nonpos h]⟩

lemma sg_mul_abs {b : Bool} {t : ℝ} (h : sg b * t = |t|) : t = |t| * sg b := by
  rw [← h]; linear_combination (-t) * sg_sq b

lemma cube_fin {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ K) (u : Fin 3 → E)
    (hu : ∀ k ∈ K, ∀ l, |⟪k, u l⟫| ≤ 1) {η : ℝ} (h1 : η < 1)
    (hp : ∀ p : Fin 3 → Bool, ∃ x ∈ K, ∀ k, 1 - η ≤ sg (p k) * ⟪x, u k⟫) :
    ∃ S : E ≃ₗ[ℝ] E, cube ⊆ S '' K ∧ ∀ x ∈ K, ∃ d ∈ cube, S x = (1 - η)⁻¹ • d := by
  have hη : 0 < 1 - η := by linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 fun l => ⟪x, u l⟫
      map_add' := by intro x y; ext l; simp [inner_add_left]
      map_smul' := by intro c x; ext l; simp [inner_smul_left] }
  have hT : ∀ x l, T x l = ⟪x, u l⟫ := fun x l => rfl
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hsub : ∀ y ∈ cube, (1 - η) • y ∈ T '' K := by
    intro y hy
    by_contra hne
    obtain ⟨a, ha, ha1⟩ := sep (hc.linear_image T) (hK.image hTc).isClosed ⟨0, h0, by simp⟩ hne
    choose p hpa using fun l => sg_abs (a l)
    obtain ⟨x, hx, hxp⟩ := hp p
    have h2 := ha _ ⟨x, hx, rfl⟩
    rw [inner3] at h2 ha1
    simp only [hT] at h2
    have e : ∀ l, (1 - η) * |a l| ≤ ⟪x, u l⟫ * a l := by
      intro l
      have h3 := mul_le_mul_of_nonneg_left (hxp l) (abs_nonneg (a l))
      have h4 := sg_mul_abs (hpa l)
      calc _ = |a l| * (1 - η) := mul_comm _ _
        _ ≤ _ := h3
        _ = ⟪x, u l⟫ * (|a l| * sg (p l)) := by ring
        _ = _ := by rw [← h4]
    have e' : ∀ l, ((1 - η) • y) l * a l ≤ (1 - η) * |a l| := by
      intro l
      have h5 : y l * a l ≤ |a l| := by
        calc _ ≤ |y l * a l| := le_abs_self _
          _ = |y l| * |a l| := abs_mul _ _
          _ ≤ 1 * |a l| := by gcongr; exact hy l
          _ = _ := one_mul _
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    linarith [e 0, e 1, e 2, e' 0, e' 1, e' 2]
  have hsurj : Function.Surjective T := by
    intro y
    set s := 1 + ∑ l, |y l| with hs
    have hs0 : 0 < s := by positivity
    have hy : s⁻¹ • y ∈ cube := by
      intro l
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs0]
      rw [inv_mul_le_iff₀ hs0]
      have := Finset.single_le_sum (f := fun l => |y l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l)
      simp only at this
      linarith
    obtain ⟨x, -, hx⟩ := hsub _ hy
    refine ⟨(s * (1 - η)⁻¹) • x, ?_⟩
    rw [map_smul, hx, smul_smul, smul_smul]
    have : s * (1 - η)⁻¹ * ((1 - η) * s⁻¹) = 1 := by field_simp
    rw [← mul_assoc] at this
    rw [this, one_smul]
  let S0 := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let S := S0.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero hη.ne'))
  have hS : ∀ x, S x = (1 - η)⁻¹ • T x := fun x => rfl
  refine ⟨S, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := hsub y hy
    exact ⟨x, hx, by rw [hS, h, inv_smul_smul₀ hη.ne']⟩
  · intro x hx
    exact ⟨T x, fun l => by rw [hT]; exact hu x hx l, hS x⟩

lemma octa_fin {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0:E) ∈ K)
    (hs : ∀ x ∈ K, -x ∈ K) (x : Fin 3 → E) (hx : ∀ l, x l ∈ K) {η : ℝ} (h1 : η < 1)
    (hp : ∀ p : Fin 3 → Bool, ∃ u : E, (∀ k ∈ K, ⟪k, u⟫ ≤ 1) ∧
      ∀ k, 1 - η ≤ sg (p k) * ⟪x k, u⟫) :
    ∃ S : E ≃ₗ[ℝ] E, octahedron ⊆ S '' K ∧ ∀ y ∈ K, ∃ d ∈ octahedron, S y = (1 - η)⁻¹ • d := by
  have hη : 0 < 1 - η := by linarith
  let T : E →ₗ[ℝ] E :=
    { toFun := fun a => a 0 • x 0 + a 1 • x 1 + a 2 • x 2
      map_add' := by intro a b; simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add,
        RingHom.id_apply] }
  have hT : ∀ a w, ⟪T a, w⟫ = a 0 * ⟪x 0, w⟫ + a 1 * ⟪x 1, w⟫ + a 2 * ⟪x 2, w⟫ := by
    intro a w
    change ⟪a 0 • x 0 + a 1 • x 1 + a 2 • x 2, w⟫ = _
    simp only [inner_add_left, inner_smul_left, conj_trivial]
  have hin : ∀ a ∈ octahedron, T a ∈ K := by
    intro a ha
    by_contra hne
    obtain ⟨w, hw, hw1⟩ := sep hc hK.isClosed h0 hne
    rw [hT] at hw1
    have e : ∀ l, a l * ⟪x l, w⟫ ≤ |a l| := by
      intro l
      have h2 : |⟪x l, w⟫| ≤ 1 := by
        rw [abs_le]
        have := hw _ (hs _ (hx l))
        rw [inner_neg_left] at this
        exact ⟨by linarith, hw _ (hx l)⟩
      calc _ ≤ |a l * ⟪x l, w⟫| := le_abs_self _
        _ = |a l| * |⟪x l, w⟫| := abs_mul _ _
        _ ≤ |a l| * 1 := by gcongr
        _ = _ := mul_one _
    have ha' : ∑ i, |a i| ≤ 1 := ha
    rw [Fin.sum_univ_three] at ha'
    linarith [e 0, e 1, e 2]
  have hlow : ∀ a, ∃ w : E, (∀ k ∈ K, ⟪k, w⟫ ≤ 1) ∧ (1 - η) * ∑ i, |a i| ≤ ⟪T a, w⟫ := by
    intro a
    choose p hpa using fun l => sg_abs (a l)
    obtain ⟨w, hw, hwp⟩ := hp p
    refine ⟨w, hw, ?_⟩
    have e : ∀ l, (1 - η) * |a l| ≤ a l * ⟪x l, w⟫ := by
      intro l
      have h3 := mul_le_mul_of_nonneg_left (hwp l) (abs_nonneg (a l))
      have h4 := sg_mul_abs (hpa l)
      calc _ = |a l| * (1 - η) := mul_comm _ _
        _ ≤ _ := h3
        _ = (|a l| * sg (p l)) * ⟪x l, w⟫ := by ring
        _ = _ := by rw [← h4]
    rw [hT, Fin.sum_univ_three]
    linarith [e 0, e 1, e 2]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨w, -, hw⟩ := hlow a
    rw [ha, inner_zero_left] at hw
    have h2 : ∑ i, |a i| ≤ 0 := by
      by_contra h; push Not at h; nlinarith [mul_pos hη h]
    ext l
    have := Finset.single_le_sum (f := fun l => |a l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l)
    have h3 : |a l| ≤ 0 := le_trans this h2
    simpa using h3
  let S0 := LinearEquiv.ofInjectiveEndo T hinj
  have hS0 : ∀ a, S0 a = T a := fun a => rfl
  refine ⟨S0.symm, ?_, ?_⟩
  · intro a ha
    exact ⟨T a, hin a ha, by rw [← hS0]; simp⟩
  · intro y hy
    refine ⟨(1 - η) • S0.symm y, ?_, by rw [inv_smul_smul₀ hη.ne']⟩
    obtain ⟨w, hw, hw2⟩ := hlow (S0.symm y)
    have e : T (S0.symm y) = y := by rw [← hS0]; simp
    rw [e] at hw2
    have h3 := hw y hy
    change ∑ i, |((1 - η) • S0.symm y) i| ≤ 1
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη, ← Finset.mul_sum]
    linarith

lemma heavy {c ε r l m s : ℝ} (hc : 0 < c) (hl : c < l) (hm : c < m)
    (h : l * (m * (1 - s^2)) ≤ 1 - r^2/3) (hr : 1 - r^2/3 ≤ 2 * ε) (hs : 0 < s) (hs1 : s^2 ≤ 1) :
    1 - 2 * ε / c^2 ≤ s := by
  have h1 : c^2 * (1 - s^2) ≤ 2 * ε := by
    have a : 0 ≤ 1 - s^2 := by linarith
    have b : c * c ≤ l * m := mul_le_mul hl.le hm.le hc.le (hc.trans hl).le
    nlinarith [mul_le_mul_of_nonneg_right b a]
  have h2 : 1 - s^2 ≤ 2 * ε / c^2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : s ≤ 1 := by nlinarith
  nlinarith

/-- The answer to the question is yes, with a linear rate. -/
theorem solution : Statement := by
  obtain ⟨c, hc, hnear⟩ := near_pat
  set e0 := min c (c^2/4) with he0
  have he0p : 0 < e0 := by positivity
  refine ⟨4 / c^2 + 2 / e0, by positivity, ?_⟩
  intro ε hε K ⟨hKc, hKk, hKi⟩ ⟨z, hz⟩ hd
  set K0 : Set E := (fun x => x - z) '' K with hK0
  have k1 : IsCompact K0 := hKk.image (by fun_prop)
  have k2 : Convex ℝ K0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
    refine ⟨s • a + t • b, hKc ha hb hs ht hst, ?_⟩
    have : z = s • z + t • z := by rw [← add_smul, hst, one_smul]
    simp only [smul_sub]
    nth_rewrite 1 [this]
    abel
  have k3 : ∀ x ∈ K0, -x ∈ K0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hz x hx, by simp only [two_smul]; abel⟩
  have k4 : (interior K0).Nonempty := by
    have : K0 = (Homeomorph.subRight z) '' K := rfl
    rw [this, ← Homeomorph.image_interior]
    exact hKi.image _
  obtain ⟨hr0, S, hS1, hS2⟩ := attain k1 k2 k3 k4 rfl
  set r := sInf {l : ℝ | 0 < l ∧ ∃ T : E →L[ℝ] E, (∀ b, ‖b‖ ≤ 1 → T b ∈ K0) ∧
      ∀ k ∈ K0, ∃ b, ‖b‖ ≤ l ∧ T b = k} with hrdef
  have hrε : √3 - ε ≤ r := by
    refine hd.trans (bmDist_le S z hr0 hS1 ?_)
    intro x hx
    have := hS2 ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨r⁻¹ • S (x - z), ?_, by rw [smul_inv_smul₀ hr0.ne']⟩
    rw [mem_closedBall_zero_iff] at this ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    simpa using this
  set K1 := S '' K0 with hK1
  have m1 : IsCompact K1 := k1.image (S : E →ₗ[ℝ] E).continuous_of_finiteDimensional
  have m2 : Convex ℝ K1 := k2.linear_image (S : E →ₗ[ℝ] E)
  have m3 : ∀ x ∈ K1, -x ∈ K1 := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, k3 x hx, by simp⟩
  have m0 : (0:E) ∈ K1 := hS1 (by simp)
  have hopt : ∀ (S' : E ≃ₗ[ℝ] E) (ρ : ℝ), 0 < ρ → Metric.closedBall (0:E) 1 ⊆ S' '' K1 →
      S' '' K1 ⊆ Metric.closedBall (0:E) ρ → r ≤ ρ := by
    intro S' ρ hρ h1 h2
    apply csInf_le ⟨0, by rintro x ⟨hx, _⟩; exact hx.le⟩
    refine ⟨hρ, LinearMap.toContinuousLinearMap ((S.trans S').symm : E →ₗ[ℝ] E), ?_, ?_⟩
    · intro b hb
      obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h1 (mem_closedBall_zero_iff.2 hb)
      rw [← h]; simpa using hk
    · intro k hk
      refine ⟨S' (S k), mem_closedBall_zero_iff.1 (h2 ⟨_, ⟨k, hk, rfl⟩, rfl⟩), by simp⟩
  obtain ⟨lam, u, mu, x, hC, hxK, huK⟩ := exists_cert m1 m2 m3 hr0 hS1 hS2 hopt
  have hr3 := rad_sq_le hC
  have hrs : r ≤ √3 := Real.le_sqrt_of_sq_le hr3
  -- transfer of a linear position of `K1` to `K`
  have trans : ∀ (D : Set E) (l : ℝ), 0 < l → (∃ S' : E ≃ₗ[ℝ] E, D ⊆ S' '' K1 ∧
      ∀ y ∈ K1, ∃ d ∈ D, S' y = l • d) → bmDist K D ≤ l := by
    rintro D l hl ⟨S', h1, h2⟩
    refine bmDist_le (S.trans S') z hl ?_ ?_
    · intro d hd
      obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h1 hd
      exact ⟨k, hk, h⟩
    · intro x hx
      exact h2 _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  by_cases hsmall : ε < e0
  · have hεc : ε < c := hsmall.trans_le (min_le_left _ _)
    have hεc2 : ε < c^2/4 := hsmall.trans_le (min_le_right _ _)
    have hs3 : √3 ^ 2 = 3 := by norm_num
    have hr2 : 1 - r^2/3 ≤ 2 * ε := by
      have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    set η := 2 * ε / c^2 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1/2 := by rw [hη, div_lt_iff₀ (by positivity)]; linarith
    have hinv : (1 - η)⁻¹ ≤ 1 + 4 / c^2 * ε := by
      have : 4 / c^2 * ε = 2 * η := by rw [hη]; ring
      rw [this, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have hpos : 0 < (1 - η)⁻¹ := by apply inv_pos.2; linarith
    have hfin : min (bmDist K octahedron) (bmDist K cube) ≤ (1 - η)⁻¹ := by
      rcases hnear r lam u mu x hC (by linarith) with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
      · refine (min_le_right _ _).trans (trans _ _ hpos ?_)
        refine cube_fin m1 m2 m0 (fun k => u (i k)) ?_ (by linarith) ?_
        · intro k hk l
          rw [abs_le]
          have := huK (i l) _ (m3 k hk)
          rw [inner_neg_left] at this
          exact ⟨by linarith, huK _ k hk⟩
        · intro p
          obtain ⟨j, hj, h | h⟩ := hp p
          · refine ⟨x j, hxK j, fun k => ?_⟩
            have e : (sg (p k) * ⟪x j, u (i k)⟫)^2 = ⟪x j, u (i k)⟫^2 := by
              rw [mul_pow, sq (sg _), sg_sq, one_mul]
            exact heavy hc (hi k) hj (by rw [e]; exact pair_le hC _ _) hr2 (h k)
              (by rw [e]; exact sq_le hC _ _)
          · refine ⟨-x j, m3 _ (hxK j), fun k => ?_⟩
            have e : (-(sg (p k) * ⟪x j, u (i k)⟫))^2 = ⟪x j, u (i k)⟫^2 := by
              rw [neg_sq, mul_pow, sq (sg _), sg_sq, one_mul]
            rw [inner_neg_left, mul_neg]
            exact heavy hc (hi k) hj (by rw [e]; exact pair_le hC _ _) hr2 (h k)
              (by rw [e]; exact sq_le hC _ _)
      · refine (min_le_left _ _).trans (trans _ _ hpos ?_)
        refine octa_fin m1 m2 m0 m3 (fun k => x (i k)) (fun k => hxK _) (by linarith) ?_
        intro p
        have sw : ∀ j k, mu (i k) * (lam j * (1 - ⟪x (i k), u j⟫^2)) ≤ 1 - r^2/3 := by
          intro j k
          have := pair_le hC j (i k)
          linarith [show mu (i k) * (lam j * (1 - ⟪x (i k), u j⟫^2)) =
            lam j * (mu (i k) * (1 - ⟪x (i k), u j⟫^2)) by ring]
        obtain ⟨j, hj, h | h⟩ := hp p
        · refine ⟨u j, huK j, fun k => ?_⟩
          have h' := h k
          rw [real_inner_comm] at h'
          have e : (sg (p k) * ⟪x (i k), u j⟫)^2 = ⟪x (i k), u j⟫^2 := by
            rw [mul_pow, sq (sg _), sg_sq, one_mul]
          exact heavy hc (hi k) hj (by rw [e]; exact sw _ _) hr2 h'
            (by rw [e]; exact sq_le hC _ _)
        · refine ⟨-u j, fun k hk => ?_, fun k => ?_⟩
          · have := huK j _ (m3 k hk)
            rwa [inner_neg_left, ← inner_neg_right] at this
          · have h' := h k
            rw [real_inner_comm] at h'
            have e : (-(sg (p k) * ⟪x (i k), u j⟫))^2 = ⟪x (i k), u j⟫^2 := by
              rw [neg_sq, mul_pow, sq (sg _), sg_sq, one_mul]
            rw [inner_neg_right, mul_neg]
            exact heavy hc (hi k) hj (by rw [e]; exact sw _ _) hr2 h'
              (by rw [e]; exact sq_le hC _ _)
    have : 0 ≤ 2 / e0 * ε := by positivity
    rw [add_mul]; linarith
  · push Not at hsmall
    have h3 : bmDist K octahedron ≤ 3 := by
      refine trans _ _ (by norm_num) ⟨LinearEquiv.refl ℝ E, ?_, ?_⟩
      · intro a ha
        have ha' : ∑ i, |a i| ≤ 1 := ha
        have : a ∈ Metric.closedBall (0:E) 1 := by
          rw [mem_closedBall_zero_iff]
          have h2 : ‖a‖^2 ≤ 1 := by
            rw [← real_inner_self_eq_norm_sq, inner3]
            rw [Fin.sum_univ_three] at ha'
            have q0 := abs_nonneg (a 0)
            have q1 := abs_nonneg (a 1)
            have q2 := abs_nonneg (a 2)
            rw [← abs_mul_abs_self (a 0), ← abs_mul_abs_self (a 1), ← abs_mul_abs_self (a 2)]
            nlinarith [mul_nonneg q0 q1, mul_nonneg q0 q2, mul_nonneg q1 q2]
          nlinarith [norm_nonneg a]
        exact ⟨a, hS1 this, rfl⟩
      · intro y hy
        refine ⟨(3:ℝ)⁻¹ • y, ?_, by simp⟩
        have hy1 : ‖y‖ ≤ r := by simpa using hS2 hy
        have hy2 : ‖y‖^2 ≤ 3 := by
          have := norm_nonneg y
          nlinarith
        rw [← real_inner_self_eq_norm_sq, inner3, ← abs_mul_abs_self (y 0),
          ← abs_mul_abs_self (y 1), ← abs_mul_abs_self (y 2)] at hy2
        change ∑ i, |((3:ℝ)⁻¹ • y) i| ≤ 1
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, Fin.sum_univ_three]
        rw [abs_of_pos (by norm_num : (0:ℝ) < 3⁻¹)]
        nlinarith [sq_nonneg (|y 0| - 1), sq_nonneg (|y 1| - 1), sq_nonneg (|y 2| - 1)]
    have h4 : 2 ≤ 2 / e0 * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he0p]; linarith
    have : 0 ≤ 4 / c^2 * ε := by positivity
    rw [add_mul]
    linarith [min_le_left (bmDist K octahedron) (bmDist K cube)]


end Swarm
