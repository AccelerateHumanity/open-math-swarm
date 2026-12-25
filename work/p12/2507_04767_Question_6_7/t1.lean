import Mathlib

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff ENNReal

namespace Swarm

/-- The oriented area `det (z, w)` of two vectors of the plane `ℝ² = ℂ`. -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- `γ` is (the 1-periodic extension to `ℝ` of) a continuous simple closed plane curve
`ℝ/ℤ → ℝ²` of length `1`, parametrized counterclockwise by arc length, which bounds a convex set.
The plane is `ℂ` with its Euclidean norm.
* `unitSpeed`: arc-length parametrization (the variation of `γ` on `[x, y]` is `y - x`);
  with period `1` this contains that the length is `1`.
* `bounds`: the image of `γ` is the boundary of a convex body `K`, and `γ` is counterclockwise:
  `K` lies to the left of every tangent vector of `γ`, wherever a tangent vector exists. -/
structure IsConvexCurve (γ : ℝ → ℂ) : Prop where
  continuous : Continuous γ
  periodic : Function.Periodic γ 1
  simple : InjOn γ (Ico 0 1)
  unitSpeed : HasUnitSpeedOn γ univ
  bounds : ∃ K : Set ℂ, Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    frontier K = range γ ∧ ∀ q v, HasDerivAt γ v q → ∀ x ∈ K, 0 ≤ cross v (x - γ q)

/-- A billiard table (an element of the set `B` of the paper): a smooth counterclockwise
arc-length parametrization `γ : ℝ/ℤ → ℝ²` of the boundary of a convex body, of length `1` and of
everywhere positive curvature. -/
structure IsBilliardTable (γ : ℝ → ℂ) : Prop where
  convexCurve : IsConvexCurve γ
  smooth : ContDiff ℝ ∞ γ
  curvature_pos : ∀ q, 0 < cross (deriv γ q) (deriv (deriv γ) q)

/-- `Γ` is a smooth homotopy `Γ s`, `s ∈ [0,1]`, from `α` to `β` through billiard tables. -/
structure IsTableHomotopy (Γ : ℝ → ℝ → ℂ) (α β : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  table : ∀ s ∈ Icc (0 : ℝ) 1, IsBilliardTable (Γ s)
  start : Γ 0 = α
  finish : Γ 1 = β

/-- The length `∫₀¹ max_q ‖∂Γ_s/∂s (q)‖ ds` of a homotopy. -/
noncomputable def homotopyLength (Γ : ℝ → ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 1, ⨆ q : ℝ, ‖derivWithin (fun t => Γ t q) (Icc (0 : ℝ) 1) s‖ₑ

/-- The geometric distance `d_B` (Definition 2.2 of the paper): the infimum of the lengths of the
smooth homotopies through billiard tables. -/
noncomputable def dB (α β : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ (Γ : ℝ → ℝ → ℂ) (_ : IsTableHomotopy Γ α β), homotopyLength Γ

/-- Question 6.7 of M. Berezovik, K. Kliakhandler, Y. Ostrover, L. Polterovich, "Billiards and
Hofer's Geometry", arXiv:2507.04767, answered affirmatively: for every continuous simple closed
plane counterclockwise arc-length parametrized curve `C` of length `1` bounding a convex set there
is a sequence of billiard tables `α i` which is Cauchy in the `d_B`-distance and which
`C⁰`-converges to `C`. -/
def Statement : Prop :=
  ∀ C : ℝ → ℂ, IsConvexCurve C →
    ∃ α : ℕ → ℝ → ℂ, (∀ i, IsBilliardTable (α i)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dB (α m) (α n) < ε) ∧
      TendstoUniformly α C atTop

/-- The unit vector with angle `x`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma e_re (x : ℝ) : (e x).re = Real.cos x := by simp [e, Complex.exp_ofReal_mul_I_re]
lemma e_im (x : ℝ) : (e x).im = Real.sin x := by simp [e, Complex.exp_ofReal_mul_I_im]
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, add_mul, Complex.exp_add]
lemma e_two_pi (x : ℝ) : e (x + 2 * Real.pi) = e x := by
  apply Complex.ext <;> simp [e_re, e_im]
lemma e_contDiff : ContDiff ℝ ∞ e := by
  unfold e
  exact ((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
lemma e_cont : Continuous e := e_contDiff.continuous
lemma e_hasDeriv (x : ℝ) : HasDerivAt e (Complex.I * e x) x := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const _
  have := h.cexp
  unfold e
  convert this using 1
  ring

lemma cross_sub_right (z a b : ℂ) : cross z (a - b) = cross z a - cross z b := by
  simp [cross]; ring
lemma cross_e_e (a b : ℝ) : cross (e a) (e b) = Real.sin (b - a) := by
  simp [cross, e_re, e_im, Real.sin_sub]; ring
lemma cross_cont : Continuous (fun p : ℂ × ℂ => cross p.1 p.2) := by
  unfold cross; fun_prop

lemma abs_cross_le (z w : ℂ) : |cross z w| ≤ ‖z‖ * ‖w‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  unfold cross
  nlinarith [sq_nonneg (z.re * w.re + z.im * w.im)]

lemma cross_hasDeriv {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => cross (f t) (g t)) (cross f' (g x) + cross (f x) g') x := by
  have r1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have r2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have r3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg)
  have r4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg)
  have := (r1.mul r4).sub (r2.mul r3)
  unfold cross
  convert this using 1
  ring

/-! ### Curves with a smooth increasing angle function are billiard tables -/

lemma unitSpeed_of_deriv {γ : ℝ → ℂ} {v : ℝ → ℂ} (hd : ∀ q, HasDerivAt γ (v q) q)
    (hv : ∀ q, ‖v q‖ = 1) : HasUnitSpeedOn γ univ := by
  have hdiff : Differentiable ℝ γ := fun q => (hd q).differentiableAt
  have hL : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnNorm_deriv_le hdiff
    intro q
    rw [(hd q).deriv, ← NNReal.coe_le_coe]
    simp [hv q]
  have hbv : LocallyBoundedVariationOn γ univ := hL.locallyBoundedVariationOn univ
  set V : ℝ → ℝ := variationOnFromTo γ univ 0 with hV
  have hVsub : ∀ x y, V y - V x = variationOnFromTo γ univ x y := by
    intro x y
    have := variationOnFromTo.add hbv (mem_univ (0:ℝ)) (mem_univ x) (mem_univ y)
    simp only [hV]; linarith
  have hup : ∀ x y : ℝ, x ≤ y → eVariationOn γ (univ ∩ Icc x y) ≤ ENNReal.ofReal (y - x) := by
    intro x y hxy
    have h1 := (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := (id : ℝ → ℝ)) (s := univ ∩ Icc x y) (fun _ _ => mem_univ _)
    have h2 := (monotone_id.monotoneOn (univ ∩ Icc x y)).eVariationOn_eq
      (a := x) (b := y) ⟨mem_univ _, left_mem_Icc.2 hxy⟩ ⟨mem_univ _, right_mem_Icc.2 hxy⟩
    have h3 : (univ ∩ Icc x y) ∩ Icc x y = univ ∩ Icc x y := by simp
    rw [h3] at h2
    refine h1.trans ?_
    rw [h2]; simp
  have hup' : ∀ x y : ℝ, x ≤ y → V y - V x ≤ y - x := by
    intro x y hxy
    rw [hVsub, variationOnFromTo.eq_of_le _ _ hxy]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hup x y hxy)
  have hlow : ∀ x y : ℝ, x ≤ y → ‖γ y - γ x‖ ≤ V y - V x := by
    intro x y hxy
    rw [hVsub, variationOnFromTo.eq_of_le _ _ hxy, ← dist_eq_norm, dist_edist]
    apply ENNReal.toReal_mono (hbv x y (mem_univ _) (mem_univ _))
    exact eVariationOn.edist_le γ ⟨mem_univ _, right_mem_Icc.2 hxy⟩ ⟨mem_univ _, left_mem_Icc.2 hxy⟩
  have hW : ∀ x, HasDerivAt (fun y => y - V y) 0 x := by
    intro x
    have hs := (hasDerivAt_iff_tendsto_slope.1 (hd x)).norm
    rw [hv x] at hs
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : Tendsto (fun y => 1 - ‖slope γ x y‖) (𝓝[≠] x) (𝓝 0) := by
      simpa using hs.const_sub 1
    apply squeeze_zero_norm' _ h0
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ x := hy
    have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy')
    rw [slope_def_field, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, div_le_iff₀ hpos, sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
    rcases le_total x y with h | h
    · have a := hup' x y h
      have b := hlow x y h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ y - x)]
      linarith
    · have a := hup' y x h
      have b := hlow y x h
      rw [norm_sub_rev] at b
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : y - x ≤ 0)]
      linarith
  have hconst := is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt)
    (fun x => (hW x).deriv)
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x _ y _ hxy
  have h1 : x - V x = y - V y := hconst x y
  have h2 : (eVariationOn γ (univ ∩ Icc x y)).toReal = y - x := by
    rw [← variationOnFromTo.eq_of_le γ univ hxy, ← hVsub]; linarith
  rw [← ENNReal.ofReal_toReal (hbv x y (mem_univ _) (mem_univ _)), h2]
  simp

lemma cross_pos_of_angle {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hθc : Continuous θ) (hθm : StrictMono θ)
    (hθp : ∀ q, θ (q + 1) = θ q + 2 * Real.pi) (hγp : Function.Periodic γ 1)
    (hd : ∀ q, HasDerivAt γ (e (θ q)) q) (a q : ℝ) (h1 : a < q) (h2 : q < a + 1) :
    0 < cross (e (θ a)) (γ q - γ a) := by
  set f : ℝ → ℝ := fun q => cross (e (θ a)) (γ q - γ a) with hf
  have hfd : ∀ q, HasDerivAt f (Real.sin (θ q - θ a)) q := by
    intro q
    have := cross_hasDeriv (hasDerivAt_const q (e (θ a))) ((hd q).sub_const (γ a))
    rw [cross_e_e] at this
    convert this using 1
    simp [cross]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q => (hfd q).continuousAt
  have f0 : f a = 0 := by simp [hf, cross]
  have f1 : f (a + 1) = 0 := by simp [hf, hγp a, cross]
  obtain ⟨b, hb, hbe⟩ : θ a + Real.pi ∈ θ '' Icc a (a + 1) := by
    apply intermediate_value_Icc (by linarith) hθc.continuousOn
    rw [hθp]; constructor <;> linarith [Real.pi_pos]
  have inc : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x).deriv]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [hθm hx.1]
    · linarith [hθm hx.2]
  have dec : StrictAntiOn f (Icc b (a + 1)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x).deriv]
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ x - θ a - Real.pi) (by linarith [hθm hx.1])
      (by have := hθm hx.2; rw [hθp] at this; linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  change 0 < f q
  rcases le_total q b with h | h
  · rw [← f0]; exact inc (left_mem_Icc.2 hb.1) ⟨h1.le, h⟩ h1
  · rw [← f1]; exact dec ⟨h, h2.le⟩ (right_mem_Icc.2 hb.2) h2

set_option maxHeartbeats 2000000 in
lemma table_of_angle {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hγs : ContDiff ℝ ∞ γ) (hθs : ContDiff ℝ ∞ θ)
    (hθd : ∀ q, 0 < deriv θ q)
    (hθp : ∀ q, θ (q + 1) = θ q + 2 * Real.pi) (hγp : Function.Periodic γ 1)
    (hd : ∀ q, HasDerivAt γ (e (θ q)) q) : IsBilliardTable γ := by
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hθD : ∀ q, HasDerivAt θ (deriv θ q) q := fun q =>
    (hθs.differentiable (by simp) q).hasDerivAt
  have hed : ∀ q, HasDerivAt (fun q => e (θ q)) (((deriv θ q : ℝ) : ℂ) * (Complex.I * e (θ q))) q := by
    intro q
    have := (e_hasDeriv (θ q)).scomp q (hθD q)
    simp only [Complex.real_smul] at this
    exact this
  have hpos := cross_pos_of_angle hθs.continuous hθm hθp hγp hd
  have hred : ∀ a q : ℝ, ∃ r, a ≤ r ∧ r < a + 1 ∧ γ r = γ q := by
    intro a q
    obtain ⟨y, hy, hy'⟩ := hγp.exists_mem_Ico one_pos q a
    exact ⟨y, hy.1, hy.2, hy'.symm⟩
  have hnn : ∀ a q, 0 ≤ cross (e (θ a)) (γ q - γ a) := by
    intro a q
    obtain ⟨r, h1, h2, h3⟩ := hred a q
    rw [← h3]
    rcases h1.eq_or_lt with rfl | h
    · simp [cross]
    · exact (hpos a r h h2).le
  have hinj : InjOn γ (Ico 0 1) := by
    have key : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, x < y → γ x ≠ γ y := by
      intro x hx y hy hxy he
      have := hpos x y hxy (by linarith [hx.1, hy.2])
      rw [he] at this
      simp [cross] at this
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact absurd he (key x hx y hy h)
    · exact h
    · exact absurd he.symm (key y hy x hx h)
  set g : ℂ → ℝ → ℝ := fun x a => cross (e (θ a)) (x - γ a) with hg
  have hgc : Continuous (fun p : ℂ × ℝ => g p.1 p.2) := by
    have h1 : Continuous fun p : ℂ × ℝ => (e (θ p.2), p.1 - γ p.2) :=
      (e_cont.comp (hθs.continuous.comp continuous_snd)).prodMk
        (continuous_fst.sub (hγs.continuous.comp continuous_snd))
    exact cross_cont.comp h1
  have hgc1 : ∀ x, Continuous (g x) := fun x => hgc.comp (by fun_prop : Continuous fun a => (x, a))
  have hgp : ∀ x a, g x (a + 1) = g x a := by
    intro x a; simp only [hg, hθp, e_two_pi, hγp a]
  have hmin : ∀ x, ∃ a, ∀ b, g x a ≤ g x b := by
    intro x
    obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
      (hgc1 x).continuousOn
    refine ⟨a, fun b => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (show Function.Periodic (g x) 1 from hgp x).exists_mem_Ico one_pos b 0
    rw [hy']
    exact ha ⟨hy.1, by linarith [hy.2]⟩
  have hglip : ∀ x y a, g x a - ‖x - y‖ ≤ g y a := by
    intro x y a
    have h := abs_cross_le (e (θ a)) (x - y)
    rw [norm_e, one_mul] at h
    have h2 := (abs_le.1 h).2
    have h3 : cross (e (θ a)) (x - y) = g x a - g y a := by simp [hg, cross]; ring
    linarith
  set K : Set ℂ := {x | ∀ a, 0 ≤ g x a} with hK
  have hKclosed : IsClosed K := by
    rw [hK, setOf_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const
      (hgc.comp (by fun_prop : Continuous fun x : ℂ => (x, a)))
  have hKconv : Convex ℝ K := by
    intro x hx y hy s t hs ht hst a
    have h1 := hx a
    have h2 := hy a
    have h3 : g (s • x + t • y) a = s * g x a + t * g y a := by
      have : s = 1 - t := by linarith
      subst this
      simp [hg, cross]; ring
    rw [h3]; positivity
  have hrange : ∀ q, γ q ∈ K := fun q a => hnn a q
  have hint : ∀ x, (∀ a, 0 < g x a) → x ∈ interior K := by
    intro x hx
    obtain ⟨a, ha⟩ := hmin x
    rw [mem_interior_iff_mem_nhds]
    apply mem_of_superset (Metric.ball_mem_nhds x (hx a))
    intro y hy b
    have := hglip x y b
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    linarith [ha b]
  have hbdd : Bornology.IsBounded K := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ a, ‖γ a‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0:ℝ) 1) hγs.continuous.continuousOn
      refine ⟨M, fun a => ?_⟩
      obtain ⟨r, h1, h2, h3⟩ := hred 0 a
      rw [← h3]; exact hM r ⟨h1, by linarith⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, fun x hx => ?_⟩
    -- an angle with `cross (e φ) x = -‖x‖`
    obtain ⟨a, ha⟩ : ∃ a, e (θ a) = e (x.arg + Real.pi / 2) := by
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (x.arg + Real.pi / 2) (θ 0)
      obtain ⟨a, -, ha⟩ : (x.arg + Real.pi / 2) + n • (2 * Real.pi) ∈ θ '' Icc 0 1 := by
        apply intermediate_value_Icc zero_le_one hθs.continuous.continuousOn
        have := hθp 0
        rw [zero_add] at this
        rw [this]; exact ⟨hn.1, hn.2.le⟩
      refine ⟨a, ?_⟩
      rw [ha]
      apply Complex.ext
      · rw [e_re, e_re]; simpa using Real.cos_add_int_mul_two_pi _ n
      · rw [e_im, e_im]; simpa using Real.sin_add_int_mul_two_pi _ n
    have h1 := hx a
    have hxe : x = (‖x‖ : ℂ) * e x.arg := by
      simp only [e]; exact (Complex.norm_mul_exp_arg_mul_I x).symm
    have h2 : cross (e (θ a)) x = -‖x‖ := by
      rw [ha]
      conv_lhs => rw [hxe]
      have : cross (e (x.arg + Real.pi / 2)) ((‖x‖ : ℂ) * e x.arg)
          = ‖x‖ * cross (e (x.arg + Real.pi / 2)) (e x.arg) := by simp [cross]; ring
      rw [this, cross_e_e]
      simp [Real.sin_neg]
    have h3 := abs_cross_le (e (θ a)) (γ a)
    rw [norm_e, one_mul] at h3
    have h4 := (abs_le.1 h3).1
    simp only [hg, cross_sub_right, h2] at h1
    linarith [hM a]
  have hne : (interior K).Nonempty := by
    refine ⟨(2:ℝ)⁻¹ • γ 0 + (2:ℝ)⁻¹ • γ (1/2), hint _ fun a => ?_⟩
    have h3 : g ((2:ℝ)⁻¹ • γ 0 + (2:ℝ)⁻¹ • γ (1/2)) a = 2⁻¹ * g (γ 0) a + 2⁻¹ * g (γ (1/2)) a := by
      simp [hg, cross]; ring
    rw [h3]
    have p1 : 0 ≤ g (γ 0) a := hnn a 0
    have p2 : 0 ≤ g (γ (1/2)) a := hnn a (1/2)
    by_contra hcon
    have z1 : g (γ 0) a = 0 := by linarith
    have z2 : g (γ (1/2)) a = 0 := by linarith
    have hz : ∀ q, g (γ q) a = 0 → γ q = γ a := by
      intro q hq
      obtain ⟨r, h1, h2, h3⟩ := hred a q
      rcases h1.eq_or_lt with rfl | h
      · exact h3.symm
      · have := hpos a r h h2
        rw [h3] at this
        simp only [hg] at hq
        linarith
    have := hinj (by simp : (0:ℝ) ∈ Ico (0:ℝ) 1) (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1)
      ((hz 0 z1).trans (hz _ z2).symm)
    norm_num at this
  have hfr : frontier K = range γ := by
    rw [hKclosed.frontier_eq]
    ext x
    constructor
    · rintro ⟨hxK, hxi⟩
      obtain ⟨a, ha⟩ := hmin x
      have h0 : g x a = 0 := by
        by_contra hcon
        exact hxi (hint x fun b => lt_of_lt_of_le (lt_of_le_of_ne (hxK a) (Ne.symm hcon)) (ha b))
      have hD : HasDerivAt (g x) (cross (((deriv θ a : ℝ) : ℂ) * (Complex.I * e (θ a))) (x - γ a)
          + cross (e (θ a)) (0 - e (θ a))) a :=
        cross_hasDeriv (hed a) ((hasDerivAt_const a x).sub (hd a))
      have hz := (show IsLocalMin (g x) a from Eventually.of_forall ha).hasDerivAt_eq_zero hD
      have hθa := hθd a
      have h5 : (e (θ a)).re * (x - γ a).re + (e (θ a)).im * (x - γ a).im = 0 := by
        have : cross (((deriv θ a : ℝ) : ℂ) * (Complex.I * e (θ a))) (x - γ a)
          + cross (e (θ a)) (0 - e (θ a)) =
          -(deriv θ a) * ((e (θ a)).re * (x - γ a).re + (e (θ a)).im * (x - γ a).im) := by
          simp [cross]; ring
        rw [this] at hz
        rcases mul_eq_zero.1 hz with h | h
        · linarith
        · exact h
      have h6 : (e (θ a)).re * (x - γ a).im - (e (θ a)).im * (x - γ a).re = 0 := h0
      have h7 : (e (θ a)).re ^ 2 + (e (θ a)).im ^ 2 = 1 := by
        rw [e_re, e_im]; exact Real.cos_sq_add_sin_sq _
      refine ⟨a, ?_⟩
      have h8 : x - γ a = 0 := by
        apply Complex.ext
        · simp only [Complex.zero_re]
          linear_combination (e (θ a)).re * h5 - (e (θ a)).im * h6 - (x - γ a).re * h7
        · simp only [Complex.zero_im]
          linear_combination (e (θ a)).im * h5 + (e (θ a)).re * h6 - (x - γ a).im * h7
      exact (sub_eq_zero.1 h8).symm
    · rintro ⟨q, rfl⟩
      refine ⟨hrange q, fun hi => ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hb⟩ := hi
      have hm : γ q - ((r/2 : ℝ) : ℂ) * (Complex.I * e (θ q)) ∈ K := by
        apply hb
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, norm_e,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]; linarith
      have h1 := hm q
      have h2 : g (γ q - ((r/2 : ℝ) : ℂ) * (Complex.I * e (θ q))) q
          = -(r/2) * ((e (θ q)).re ^ 2 + (e (θ q)).im ^ 2) := by
        simp [hg, cross]; ring
      rw [h2, e_re, e_im, Real.cos_sq_add_sin_sq] at h1
      linarith
  have hder : deriv γ = fun q => e (θ q) := funext fun q => (hd q).deriv
  refine ⟨⟨hγs.continuous, hγp, hinj, unitSpeed_of_deriv hd fun q => norm_e _,
    K, hKconv, Metric.isCompact_of_isClosed_isBounded hKclosed hbdd, hne, hfr, ?_⟩, hγs, ?_⟩
  · intro q v hv x hx
    rw [hv.unique (hd q)]
    exact hx q
  · intro q
    rw [hder, (hed q).deriv]
    have : cross (e (θ q)) (((deriv θ q : ℝ) : ℂ) * (Complex.I * e (θ q)))
        = deriv θ q * ((e (θ q)).re ^ 2 + (e (θ q)).im ^ 2) := by simp [cross]; ring
    rw [this, e_re, e_im, Real.cos_sq_add_sin_sq, mul_one]
    exact hθd q

/-! ### The support-type data `S`, `p` of a table and the linear homotopy -/

/-- `S` is the arc length as a function of the tangent angle, `p` the boundary point as a function
of the tangent angle. -/
structure Datum (S : ℝ → ℝ) (p : ℝ → ℂ) : Prop where
  Ss : ContDiff ℝ ∞ S
  ps : ContDiff ℝ ∞ p
  Sd : ∀ x, 0 < deriv S x
  Sp : ∀ x, S (x + 2 * Real.pi) = S x + 1
  pd : ∀ x, HasDerivAt p ((deriv S x : ℝ) * e x) x
  pp : ∀ x, p (x + 2 * Real.pi) = p x

/-- The curve with data `S`, `p`, starting at the point `c`. -/
noncomputable def table (S : ℝ → ℝ) (p : ℝ → ℂ) (c : ℂ) (q : ℝ) : ℂ :=
  p (Function.invFun S q) - p (Function.invFun S 0) + c

lemma surj_of_quasi {S : ℝ → ℝ} (hc : Continuous S) (hp : ∀ x, S (x + 2 * Real.pi) = S x + 1) :
    Function.Surjective S := by
  have hn : ∀ n : ℕ, S (n * (2 * Real.pi)) = S 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hp (k * (2 * Real.pi))
      rw [ih] at this
      push_cast
      rw [add_mul, one_mul, this]; ring
  have hn' : ∀ n : ℕ, S (-(n * (2 * Real.pi))) = S 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hp (-((k + 1 : ℕ) * (2 * Real.pi)))
      have h2 : -(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = -(k * (2 * Real.pi)) := by
        push_cast; ring
      rw [h2, ih] at this
      push_cast at this ⊢
      linarith
  intro q
  obtain ⟨n, hn1⟩ := exists_nat_ge |q - S 0|
  have h := abs_le.1 hn1
  have hle : -((n:ℝ) * (2 * Real.pi)) ≤ n * (2 * Real.pi) := by
    have : 0 ≤ (n:ℝ) * (2 * Real.pi) := by positivity
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hc.continuousOn
    (show q ∈ Icc _ _ by rw [hn, hn']; constructor <;> linarith)
  exact ⟨x, hx⟩

lemma joint_inverse {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ s x, 0 < deriv (fun y => F (s, y)) x)
    (hp : ∀ s x, F (s, x + 2 * Real.pi) = F (s, x) + 1) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => Function.invFun (fun y => F (z.1, y)) z.2) := by
  have hFc := hF.continuous
  have hsm : ∀ s, StrictMono fun y => F (s, y) := fun s => strictMono_of_deriv_pos (hd s)
  have hsu : ∀ s, Function.Surjective fun y => F (s, y) := fun s =>
    surj_of_quasi (hFc.comp (by fun_prop : Continuous fun y : ℝ => (s, y))) (hp s)
  set θ : ℝ × ℝ → ℝ := fun z => Function.invFun (fun y => F (z.1, y)) z.2 with hθ
  have r1 : ∀ z : ℝ × ℝ, F (z.1, θ z) = z.2 := fun z =>
    Function.rightInverse_invFun (hsu z.1) z.2
  have r2 : ∀ z : ℝ × ℝ, θ (z.1, F z) = z.2 := fun z =>
    Function.leftInverse_invFun (hsm z.1).injective z.2
  have hθc : Continuous θ := by
    rw [OrderTopology.continuous_iff]
    intro a
    have c1 : Continuous fun z : ℝ × ℝ => F (z.1, a) :=
      hFc.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, a))
    constructor
    · have : θ ⁻¹' Ioi a = {z | F (z.1, a) < z.2} := by
        ext z
        simp only [mem_preimage, mem_Ioi, mem_setOf_eq]
        conv_rhs => rw [← r1 z]
        exact (hsm z.1).lt_iff_lt.symm
      rw [this]; exact isOpen_lt c1 continuous_snd
    · have : θ ⁻¹' Iio a = {z | z.2 < F (z.1, a)} := by
        ext z
        simp only [mem_preimage, mem_Iio, mem_setOf_eq]
        conv_rhs => rw [← r1 z]
        exact (hsm z.1).lt_iff_lt.symm
      rw [this]; exact isOpen_lt continuous_snd c1
  let H : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun z => (z.1, F z)
      invFun := fun z => (z.1, θ z)
      left_inv := fun z => Prod.ext rfl (r2 z)
      right_inv := fun z => Prod.ext rfl (r1 z)
      continuous_toFun := continuous_fst.prodMk hFc
      continuous_invFun := continuous_fst.prodMk hθc }
  have hFd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable (by simp) z).hasFDerivAt
  have hL : ∀ z : ℝ × ℝ, 0 < fderiv ℝ F z (0, 1) := by
    intro z
    have h1 : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have h2 := (hFd z).comp_hasDerivAt z.2 h1
    have h3 := hd z.1 z.2
    have h4 : deriv (fun y => F (z.1, y)) z.2 = fderiv ℝ F z (0, 1) := h2.deriv
    rwa [h4] at h3
  have hsplit : ∀ (z : ℝ × ℝ) (w : ℝ × ℝ),
      fderiv ℝ F z w = fderiv ℝ F z (w.1, 0) + w.2 * fderiv ℝ F z (0, 1) := by
    intro z w
    have : w = (w.1, 0) + w.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  let L : ℝ × ℝ → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun z =>
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((fderiv ℝ F z (0, 1))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
          (fderiv ℝ F z).comp ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)))))
      (by
        intro w
        have h0 := (hL z).ne'
        refine Prod.ext (by simp) ?_
        have := hsplit z w
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [this]; field_simp; ring)
      (by
        intro w
        have h0 := (hL z).ne'
        refine Prod.ext (by simp) ?_
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [hsplit]; field_simp; ring)
  have hH : ContDiff ℝ ∞ H.symm := by
    apply H.contDiff_symm (f₀' := L)
    · intro z
      exact hasFDerivAt_fst.prodMk (hFd z)
    · exact contDiff_fst.prodMk hF
  exact contDiff_snd.comp hH

lemma Datum.bij {S p} (h : Datum S p) : Function.Bijective S :=
  ⟨(strictMono_of_deriv_pos h.Sd).injective, surj_of_quasi h.Ss.continuous h.Sp⟩

lemma Datum.right {S p} (h : Datum S p) (q : ℝ) : S (Function.invFun S q) = q :=
  Function.rightInverse_invFun h.bij.2 q

lemma Datum.inv_add {S p} (h : Datum S p) (q : ℝ) :
    Function.invFun S (q + 1) = Function.invFun S q + 2 * Real.pi := by
  apply h.bij.1
  rw [h.right, h.Sp, h.right]

lemma Datum.inv_smooth {S p} (h : Datum S p) : ContDiff ℝ ∞ (Function.invFun S) := by
  have := joint_inverse (F := fun z => S z.2) (h.Ss.comp contDiff_snd) (fun _ => h.Sd)
    (fun _ => h.Sp)
  exact this.comp (contDiff_prodMk_right (0:ℝ))

lemma Datum.inv_deriv {S p} (h : Datum S p) (q : ℝ) :
    HasDerivAt (Function.invFun S) (deriv S (Function.invFun S q))⁻¹ q := by
  apply HasDerivAt.of_local_left_inverse h.inv_smooth.continuous.continuousAt
    ((h.Ss.differentiable (by simp)) _).hasDerivAt (h.Sd _).ne'
  exact Eventually.of_forall h.right

lemma Datum.table_deriv {S p} (h : Datum S p) (c : ℂ) (q : ℝ) :
    HasDerivAt (table S p c) (e (Function.invFun S q)) q := by
  have h1 := (h.pd (Function.invFun S q)).scomp q (h.inv_deriv q)
  have h2 := (h1.sub_const (p (Function.invFun S 0))).add_const c
  have h0 : ((deriv S (Function.invFun S q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (h.Sd _).ne'
  have h3 : (deriv S (Function.invFun S q))⁻¹ •
      (((deriv S (Function.invFun S q) : ℝ) : ℂ) * e (Function.invFun S q))
      = e (Function.invFun S q) := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [h3] at h2
  exact h2

lemma Datum.isTable {S p} (h : Datum S p) (c : ℂ) : IsBilliardTable (table S p c) := by
  apply table_of_angle (θ := Function.invFun S) _ h.inv_smooth _ h.inv_add _ (h.table_deriv c)
  · exact ((h.ps.comp h.inv_smooth).sub contDiff_const).add contDiff_const
  · intro q; rw [(h.inv_deriv q).deriv]; exact inv_pos.2 (h.Sd _)
  · intro q; simp only [table, h.inv_add, h.pp]

lemma Datum.combo {S₀ S₁ p₀ p₁} (h₀ : Datum S₀ p₀) (h₁ : Datum S₁ p₁) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Datum (fun x => (1 - t) * S₀ x + t * S₁ x)
      (fun x => ((1 - t : ℝ) : ℂ) * p₀ x + (t : ℂ) * p₁ x) := by
  have hD : ∀ x, HasDerivAt (fun x => (1 - t) * S₀ x + t * S₁ x)
      ((1 - t) * deriv S₀ x + t * deriv S₁ x) x := fun x =>
    (((h₀.Ss.differentiable (by simp) x).hasDerivAt).const_mul _).add
      (((h₁.Ss.differentiable (by simp) x).hasDerivAt).const_mul _)
  refine ⟨(contDiff_const.mul h₀.Ss).add (contDiff_const.mul h₁.Ss),
    (contDiff_const.mul h₀.ps).add (contDiff_const.mul h₁.ps), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hD x).deriv]
    rcases ht0.eq_or_lt with rfl | h
    · simpa using h₀.Sd x
    · have a := mul_pos h (h₁.Sd x)
      have b := mul_nonneg (sub_nonneg.2 ht1) (h₀.Sd x).le
      linarith
  · intro x; simp only [h₀.Sp, h₁.Sp]; ring
  · intro x
    have := ((h₀.pd x).const_mul (((1 - t : ℝ) : ℂ))).add ((h₁.pd x).const_mul (t : ℂ))
    rw [(hD x).deriv]
    convert this using 1
    push_cast; ring
  · intro x; simp only [h₀.pp, h₁.pp]

set_option maxHeartbeats 1000000 in
lemma dB_le {S₀ S₁ p₀ p₁} (h₀ : Datum S₀ p₀) (h₁ : Datum S₁ p₁) (c : ℂ) (M : ℝ)
    (hM : ∀ x y, x ≤ y → y ≤ x + 2 * Real.pi →
      ‖((p₁ y - p₀ y) - ((S₁ y - S₀ y : ℝ) : ℂ) * e y)
        - ((p₁ x - p₀ x) - ((S₁ x - S₀ x : ℝ) : ℂ) * e x)‖ ≤ M) :
    dB (table S₀ p₀ c) (table S₁ p₁ c) ≤ ENNReal.ofReal M := by
  set χ : ℝ → ℝ := Real.smoothTransition with hχ
  have χs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have χ0 : ∀ s, 0 ≤ χ s := Real.smoothTransition.nonneg
  have χ1 : ∀ s, χ s ≤ 1 := Real.smoothTransition.le_one
  have χm : Monotone χ := Real.smoothTransition.monotone
  have χd : ∀ s, HasDerivAt χ (deriv χ s) s := fun s => (χs.differentiable (by simp) s).hasDerivAt
  have χd0 : ∀ s, 0 ≤ deriv χ s := fun s => χm.deriv_nonneg
  set SS : ℝ → ℝ → ℝ := fun s x => (1 - χ s) * S₀ x + χ s * S₁ x with hSS
  set PP : ℝ → ℝ → ℂ := fun s x => ((1 - χ s : ℝ) : ℂ) * p₀ x + (χ s : ℂ) * p₁ x with hPP
  have hdat : ∀ s, Datum (SS s) (PP s) := fun s => h₀.combo h₁ (χ0 s) (χ1 s)
  set θ : ℝ → ℝ → ℝ := fun s q => Function.invFun (SS s) q with hθ
  have hSSs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => SS z.1 z.2) :=
    ((contDiff_const.sub (χs.comp contDiff_fst)).mul (h₀.Ss.comp contDiff_snd)).add
      ((χs.comp contDiff_fst).mul (h₁.Ss.comp contDiff_snd))
  have hPPs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 z.2) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (χs.comp contDiff_fst))).mul
      (h₀.ps.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp (χs.comp contDiff_fst)).mul (h₁.ps.comp contDiff_snd))
  have hθs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => θ z.1 z.2) :=
    joint_inverse hSSs (fun s => (hdat s).Sd) (fun s => (hdat s).Sp)
  have hcs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 (θ z.1 z.2)) :=
    hPPs.comp (contDiff_fst.prodMk hθs)
  set Γ : ℝ → ℝ → ℂ := fun s => table (SS s) (PP s) c with hΓ
  have hΓs : ContDiff ℝ ∞ (Function.uncurry Γ) := by
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 (θ z.1 0)) :=
      hcs.comp (contDiff_fst.prodMk contDiff_const)
    exact (hcs.sub h2).add contDiff_const
  have hhom : IsTableHomotopy Γ (table S₀ p₀ c) (table S₁ p₁ c) := by
    refine ⟨hΓs.contDiffOn, fun s _ => (hdat s).isTable c, ?_, ?_⟩
    · simp only [hΓ, hSS, hPP, hχ, Real.smoothTransition.zero]; simp
    · simp only [hΓ, hSS, hPP, hχ, Real.smoothTransition.one]; simp
  set W : ℝ → ℂ := fun x => (p₁ x - p₀ x) - ((S₁ x - S₀ x : ℝ) : ℂ) * e x with hW
  have hWp : ∀ x, W (x + 2 * Real.pi) = W x := by
    intro x; simp only [hW, h₀.pp, h₁.pp, h₀.Sp, h₁.Sp, e_two_pi]; push_cast; ring
  have key : ∀ s q, HasDerivAt (fun t => PP t (θ t q)) ((deriv χ s : ℂ) * W (θ s q)) s := by
    intro s q
    have hω : HasDerivAt (fun t => θ t q) (deriv (fun t => θ t q) s) s :=
      ((hθs.comp (contDiff_prodMk_left q)).differentiable (by simp) s).hasDerivAt
    set ω' := deriv (fun t => θ t q) s
    have a0 := ((h₀.Ss.differentiable (by simp) (θ s q)).hasDerivAt).comp s hω
    have a1 := ((h₁.Ss.differentiable (by simp) (θ s q)).hasDerivAt).comp s hω
    have a2 := (((χd s).const_sub 1).mul a0).add ((χd s).mul a1)
    have a3 : HasDerivAt (fun _ : ℝ => q) _ s :=
      a2.congr_of_eventuallyEq (Eventually.of_forall fun t => ((hdat t).right q).symm)
    have a4 := a3.unique (hasDerivAt_const s q)
    have b0 := (h₀.pd (θ s q)).scomp s hω
    have b1 := (h₁.pd (θ s q)).scomp s hω
    have b2 := ((((χd s).const_sub 1).ofReal_comp).mul b0).add (((χd s).ofReal_comp).mul b1)
    have a5 := congrArg (fun r : ℝ => (r : ℂ)) a4
    simp only [Function.comp] at a5
    push_cast at a5
    refine b2.congr_deriv ?_
    simp only [Function.comp, Complex.real_smul, hW]
    push_cast
    linear_combination (e (θ s q)) * a5
  have hder : ∀ s q, HasDerivAt (fun t => Γ t q)
      ((deriv χ s : ℂ) * (W (θ s q) - W (θ s 0))) s := by
    intro s q
    refine (((key s q).sub (key s 0)).add_const c).congr_deriv ?_
    ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 le_rfl (by positivity))
  have hbound : ∀ s q, ‖W (θ s q) - W (θ s 0)‖ ≤ M := by
    intro s q
    have hper : Function.Periodic (fun q => W (θ s q)) 1 := by
      intro q; simp only [hθ, (hdat s).inv_add, hWp]
    obtain ⟨r, hr, hr'⟩ := hper.exists_mem_Ico one_pos q 0
    simp only at hr'
    rw [hr']
    have hmono : Monotone (θ s) := by
      intro a b hab
      by_contra hcon
      have := strictMono_of_deriv_pos (hdat s).Sd (not_le.1 hcon)
      rw [(hdat s).right, (hdat s).right] at this
      linarith
    apply hM _ _ (hmono hr.1)
    have h1 := (hdat s).inv_add 0
    rw [zero_add] at h1
    calc θ s r ≤ θ s 1 := hmono (by linarith [hr.2])
      _ = _ := h1
  refine (iInf₂_le Γ hhom).trans ?_
  have hint : ∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal (deriv χ s * M) = ENNReal.ofReal M := by
    have hc : Continuous fun s => deriv χ s * M :=
      (χs.continuous_deriv (by simp)).mul continuous_const
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => (χd x).differentiableAt)
          ((χs.continuous_deriv (by simp)).intervalIntegrable _ _)]
      simp [hχ, Real.smoothTransition.one, Real.smoothTransition.zero]
    · exact hc.continuousOn.integrableOn_Icc
    · exact Eventually.of_forall fun s => mul_nonneg (χd0 s) hM0
  rw [← hint]
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  apply iSup_le
  intro q
  rw [(hder s q).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos s hs), ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χd0 s)]
  exact mul_le_mul_of_nonneg_left (hbound s q) (χd0 s)

end Swarm
