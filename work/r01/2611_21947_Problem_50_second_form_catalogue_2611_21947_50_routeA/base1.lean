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

