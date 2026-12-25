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
  exact this.congr_deriv (by simp [cross]; ring)

attribute [irreducible] e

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
    rw [hK, ofPred_forall]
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
      · rw [e_re, e_re]; simp only [zsmul_eq_mul]; exact Real.cos_add_int_mul_two_pi _ n
      · rw [e_im, e_im]; simp only [zsmul_eq_mul]; exact Real.sin_add_int_mul_two_pi _ n
    have h1 := hx a
    have hxe : x = (‖x‖ : ℂ) * e x.arg := by
      simp only [e]; exact (Complex.norm_mul_exp_arg_mul_I x).symm
    have h2 : cross (e (θ a)) x = -‖x‖ := by
      rw [ha]
      have : cross (e (x.arg + Real.pi / 2)) ((‖x‖ : ℂ) * e x.arg)
          = ‖x‖ * cross (e (x.arg + Real.pi / 2)) (e x.arg) := by simp [cross]; ring
      rw [congrArg (cross (e (x.arg + Real.pi / 2))) hxe, this, cross_e_e]
      simp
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
        simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
        conv_rhs => rw [← r1 z]
        exact (hsm z.1).lt_iff_lt.symm
      rw [this]; exact isOpen_lt c1 continuous_snd
    · have : θ ⁻¹' Iio a = {z | z.2 < F (z.1, a)} := by
        ext z
        simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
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
        simp only [ContinuousLinearMap.prod_apply, smul_apply,
          sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [this]; field_simp; ring)
      (by
        intro w
        have h0 := (hL z).ne'
        refine Prod.ext (by simp) ?_
        simp only [ContinuousLinearMap.prod_apply, smul_apply,
          sub_apply, ContinuousLinearMap.comp_apply,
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
  have key : ∀ s q, HasDerivAt (fun t => PP t (θ t q)) (((deriv χ s : ℝ) : ℂ) * W (θ s q)) s := by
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
      (((deriv χ s : ℝ) : ℂ) * (W (θ s q) - W (θ s 0))) s := by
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

/-! ### Averaging a step kernel over the tangent angles of the curve -/

lemma avg_deriv {K : Type*} [RCLike K] {F F' : ℝ → K} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF'c : Continuous F') {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K} (hw : Measurable w)
    (hw1 : ∀ q, ‖w q‖ ≤ 1) (φ : ℝ) :
    HasDerivAt (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q)
      (∫ q in (0:ℝ)..1, F' (φ - Θ q) * w q) φ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hΘm : Measurable Θ := hΘ.measurable
  have hmem : ∀ q ∈ Ι (0:ℝ) 1, ∀ x ∈ Metric.ball φ 1,
      x - Θ q ∈ Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0) := by
    intro q hq x hx
    rw [uIoc_of_le zero_le_one] at hq
    rw [Real.ball_eq_Ioo] at hx
    have h1 := hΘ hq.1.le
    have h2 := hΘ hq.2
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0)) hF'c.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0)) hFc.continuousOn
  have hmeas : ∀ (G : ℝ → K), Continuous G → ∀ x : ℝ,
      Measurable (fun q => G (x - Θ q) * w q) := fun G hG x =>
    (hG.measurable.comp (measurable_const.sub hΘm)).mul hw
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => F (x - Θ q) * w q) (F' := fun x q => F' (x - Θ q) * w q)
    (bound := fun _ => B) (Metric.ball_mem_nhds φ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (hmeas F hFc x).aestronglyMeasurable
  · rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by simp) (hmeas F hFc φ).aestronglyMeasurable B' ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun q hq => ?_)
    rw [norm_mul]
    have h1 := hB' _ (hmem q hq φ (Metric.mem_ball_self one_pos))
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans h1
  · exact (hmeas F' hF'c φ).aestronglyMeasurable
  · refine Eventually.of_forall fun q hq x hx => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans (hB _ (hmem q hq x hx))
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun q _ x _ => ?_
    exact ((hF (x - Θ q)).comp_sub_const x (Θ q)).mul_const (w q)

lemma avg_smooth {K : Type*} [RCLike K] {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K}
    (hw : Measurable w) (hw1 : ∀ q, ‖w q‖ ≤ 1) {F : ℝ → K} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q) := by
  have hd : ∀ F : ℝ → K, ContDiff ℝ ∞ F → ∀ φ,
      HasDerivAt (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q)
        (∫ q in (0:ℝ)..1, deriv F (φ - Θ q) * w q) φ := fun F hF φ =>
    avg_deriv (fun x => (hF.differentiable (by simp) x).hasDerivAt)
      (hF.continuous_deriv (by simp)) hΘ hw hw1 φ
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hd F hF x).continuousAt)
  | succ n ih =>
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd F hF x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q) =
      fun φ => ∫ q in (0:ℝ)..1, deriv F (φ - Θ q) * w q from funext fun x => (hd F hF x).deriv]
    exact ih (contDiff_infty_iff_deriv.1 hF).2

/-- A smooth increasing step function with `E (x + 2π) = E x + 1`. -/
structure Ker (E : ℝ → ℝ) : Prop where
  Es : ContDiff ℝ ∞ E
  Ed : ∀ x, 0 < deriv E x
  Ep : ∀ x, E (x + 2 * Real.pi) = E x + 1

/-- The primitive of `E' e`. -/
noncomputable def Q (E : ℝ → ℝ) (x : ℝ) : ℂ := ∫ u in (0:ℝ)..x, ((deriv E u : ℝ) : ℂ) * e u

/-- The averaged arc-length function. -/
noncomputable def avS (Θ E : ℝ → ℝ) (φ : ℝ) : ℝ := ∫ q in (0:ℝ)..1, E (φ - Θ q) * 1

/-- The averaged boundary point. -/
noncomputable def avP (Θ E : ℝ → ℝ) (φ : ℝ) : ℂ := ∫ q in (0:ℝ)..1, Q E (φ - Θ q) * e (Θ q)

lemma Ker.contd {E} (h : Ker E) : ContDiff ℝ ∞ (fun u => ((deriv E u : ℝ) : ℂ) * e u) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 h.Es).2).mul e_contDiff

lemma Ker.Qd {E} (h : Ker E) (x : ℝ) : HasDerivAt (Q E) (((deriv E x : ℝ) : ℂ) * e x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.contd.continuous.intervalIntegrable _ _)
    h.contd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    h.contd.continuous.continuousAt

lemma Ker.Qs {E} (h : Ker E) : ContDiff ℝ ∞ (Q E) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (h.Qd x).differentiableAt, ?_⟩
  rw [show deriv (Q E) = _ from funext fun x => (h.Qd x).deriv]
  exact h.contd

lemma Ker.dp {E} (h : Ker E) (x : ℝ) : deriv E (x + 2 * Real.pi) = deriv E x := by
  have h1 := ((h.Es.differentiable (by simp) (x + 2 * Real.pi)).hasDerivAt).comp_add_const x
    (2 * Real.pi)
  have h2 := ((h.Es.differentiable (by simp) x).hasDerivAt).add_const 1
  have h3 : (fun x => E (x + 2 * Real.pi)) = fun x => E x + 1 := funext h.Ep
  rw [h3] at h1
  exact h1.unique h2

lemma Ker.Qp {E} (h : Ker E) (x : ℝ) :
    Q E (x + 2 * Real.pi) = Q E x + Q E (2 * Real.pi) := by
  have hd : ∀ x, HasDerivAt (fun x => Q E (x + 2 * Real.pi) - Q E x) 0 x := by
    intro x
    have := ((h.Qd (x + 2 * Real.pi)).comp_add_const x (2 * Real.pi)).sub (h.Qd x)
    refine this.congr_deriv ?_
    rw [h.dp, e_two_pi, sub_self]
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  have h0 : Q E 0 = 0 := by simp [Q]
  simp only [zero_add, h0, sub_zero] at this
  rw [← this]; ring

lemma avg_ii {K : Type*} [RCLike K] {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K}
    (hw : Measurable w) (hw1 : ∀ q, ‖w q‖ ≤ 1) {F : ℝ → K} (hF : Continuous F) (φ a b : ℝ) :
    IntervalIntegrable (fun q => F (φ - Θ q) * w q) volume a b := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - Θ (max a b)) (φ - Θ (min a b))) hF.continuousOn
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp)
    ((hF.measurable.comp (measurable_const.sub hΘ.measurable)).mul hw).aestronglyMeasurable B ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun q hq => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans (hB _ ?_)
  have h1 := hΘ hq.1.le
  have h2 := hΘ hq.2
  constructor <;> linarith

lemma e_meas {Θ : ℝ → ℝ} (hΘ : Monotone Θ) : Measurable fun q => e (Θ q) :=
  e_cont.measurable.comp hΘ.measurable

lemma Ker.datum {E} (h : Ker E) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0) : Datum (avS Θ E) (avP Θ E) := by
  have hSd : ∀ φ, HasDerivAt (avS Θ E) (∫ q in (0:ℝ)..1, deriv E (φ - Θ q) * 1) φ := fun φ =>
    avg_deriv (fun x => (h.Es.differentiable (by simp) x).hasDerivAt)
      (h.Es.continuous_deriv (by simp)) hΘ measurable_const (by simp) φ
  refine ⟨avg_smooth hΘ measurable_const (by simp) h.Es,
    avg_smooth hΘ (e_meas hΘ) (fun q => (norm_e _).le) h.Qs, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hSd x).deriv]
    apply intervalIntegral.intervalIntegral_pos_of_pos _ (fun q => by simpa using h.Ed _) one_pos
    exact avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp)
      (h.Es.continuous_deriv (by simp)) x 0 1
  · intro x
    have h1 : ∀ q, E (x + 2 * Real.pi - Θ q) * 1 = E (x - Θ q) * 1 + 1 := by
      intro q
      rw [show x + 2 * Real.pi - Θ q = x - Θ q + 2 * Real.pi by ring, h.Ep]; ring
    simp only [avS, h1]
    rw [intervalIntegral.integral_add (avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp)
      h.Es.continuous x 0 1) intervalIntegrable_const]
    simp
  · intro x
    refine (avg_deriv h.Qd h.contd.continuous hΘ (e_meas hΘ)
      (fun q => (norm_e _).le) x).congr_deriv ?_
    rw [(hSd x).deriv, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    congr 1
    funext q
    have : e x = e (x - Θ q) * e (Θ q) := by rw [← e_add]; congr 1; ring
    rw [this]; push_cast; ring
  · intro x
    have h1 : ∀ q, Q E (x + 2 * Real.pi - Θ q) * e (Θ q)
        = Q E (x - Θ q) * e (Θ q) + Q E (2 * Real.pi) * e (Θ q) := by
      intro q
      rw [show x + 2 * Real.pi - Θ q = x - Θ q + 2 * Real.pi by ring, h.Qp]; ring
    simp only [avP, h1]
    rw [intervalIntegral.integral_add (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le)
      h.Qs.continuous x 0 1), intervalIntegral.integral_const_mul, hcl]
    · simp
    · exact avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le)
        (F := fun _ => Q E (2 * Real.pi)) continuous_const x 0 1

/-- The key estimate: the distance of two averaged tables is at most the `L¹`-distance of the
kernels, whatever the curve. -/
lemma dB_ker_le {E₀ E₁} (h₀ : Ker E₀) (h₁ : Ker E₁) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0) (c : ℂ) :
    dB (table (avS Θ E₀) (avP Θ E₀) c) (table (avS Θ E₁) (avP Θ E₁) c)
      ≤ ENNReal.ofReal (∫ x in (0:ℝ)..(2 * Real.pi), |E₁ x - E₀ x|) := by
  apply dB_le (h₀.datum hΘ hcl) (h₁.datum hΘ hcl)
  set M := ∫ x in (0:ℝ)..(2 * Real.pi), |E₁ x - E₀ x| with hM
  set D : ℝ → ℝ := fun x => E₁ x - E₀ x with hD
  have hDc : Continuous D := h₁.Es.continuous.sub h₀.Es.continuous
  have hDp : Function.Periodic (fun x => |D x|) (2 * Real.pi) := by
    intro x; simp only [hD, h₀.Ep, h₁.Ep]; congr 1; ring
  set R : ℝ → ℂ := fun x => (Q E₁ x - Q E₀ x) - ((D x : ℝ) : ℂ) * e x with hR
  have hRd : ∀ x, HasDerivAt R (-(((D x : ℝ) : ℂ) * (Complex.I * e x))) x := by
    intro x
    have d1 := (h₁.Es.differentiable (by simp) x).hasDerivAt
    have d0 := (h₀.Es.differentiable (by simp) x).hasDerivAt
    have := ((h₁.Qd x).sub (h₀.Qd x)).sub (((d1.sub d0).ofReal_comp).mul (e_hasDeriv x))
    refine this.congr_deriv ?_
    simp only [hD, Pi.sub_apply]
    push_cast; ring
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun x => (hRd x).continuousAt
  have hdc : Continuous fun x => -(((D x : ℝ) : ℂ) * (Complex.I * e x)) :=
    ((Complex.continuous_ofReal.comp hDc).mul (continuous_const.mul e_cont)).neg
  have hRM : ∀ x y, x ≤ y → y ≤ x + 2 * Real.pi → ‖R y - R x‖ ≤ M := by
    intro x y hxy hyx
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hRd t)
      (hdc.intervalIntegrable _ _)]
    calc _ ≤ ∫ t in x..y, ‖-(((D t : ℝ) : ℂ) * (Complex.I * e t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
      _ = ∫ t in x..y, |D t| := by
          congr 1; funext t; simp [norm_e]
      _ ≤ ∫ t in x..(x + 2 * Real.pi), |D t| :=
          intervalIntegral.integral_mono_interval le_rfl hxy hyx
            (Eventually.of_forall fun t => abs_nonneg _) (hDc.abs.intervalIntegrable _ _)
      _ = M := by rw [hDp.intervalIntegral_add_eq x 0, zero_add]
  have hrep : ∀ φ, (avP Θ E₁ φ - avP Θ E₀ φ) - ((avS Θ E₁ φ - avS Θ E₀ φ : ℝ) : ℂ) * e φ
      = ∫ q in (0:ℝ)..1, R (φ - Θ q) * e (Θ q) := by
    intro φ
    have i1 := avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) h₁.Qs.continuous φ 0 1
    have i0 := avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) h₀.Qs.continuous φ 0 1
    have j1 := avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) h₁.Es.continuous φ 0 1
    have j0 := avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) h₀.Es.continuous φ 0 1
    have k := ((j1.sub j0).ofReal (𝕜 := ℂ)).mul_const (e φ)
    unfold avP avS
    rw [← intervalIntegral.integral_sub i1 i0, ← intervalIntegral.integral_sub j1 j0,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (i1.sub i0) k]
    congr 1
    funext q
    have : e φ = e (φ - Θ q) * e (Θ q) := by rw [← e_add]; congr 1; ring
    simp only [hR, hD, this]; push_cast; ring
  intro x y hxy hyx
  rw [hrep, hrep, ← intervalIntegral.integral_sub
    (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) hRc y 0 1)
    (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) hRc x 0 1)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := M)
    (f := fun q => R (y - Θ q) * e (Θ q) - R (x - Θ q) * e (Θ q)) (fun q _ => by
      rw [← sub_mul, norm_mul, norm_e, mul_one]
      exact hRM _ _ (by linarith) (by linarith))
  simpa using this

/-! ### The Poisson kernels -/

/-- The primitive of the Poisson kernel of the disc of radius `r`. -/
noncomputable def pk (r x : ℝ) : ℝ :=
  1 / 2 + x / (2 * Real.pi) +
    Real.arctan (r * Real.sin x / (1 - r * Real.cos x)) / Real.pi

lemma pk_den {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (x : ℝ) : 0 < 1 - r * Real.cos x := by
  have := mul_le_of_le_one_right h0 (Real.cos_le_one x)
  linarith

lemma pk_ker {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Ker (pk r) := by
  have hden := pk_den h0 h1
  have hd : ∀ x, HasDerivAt (pk r) ((1 - r ^ 2) /
      (2 * Real.pi * ((1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2))) x := by
    intro x
    have hne := (hden x).ne'
    have a1 := ((Real.hasDerivAt_sin x).const_mul r).div
      (((Real.hasDerivAt_cos x).const_mul r).const_sub 1) hne
    have a2 := ((((hasDerivAt_id x).div_const (2 * Real.pi)).const_add (1/2)).add
      (a1.arctan.div_const Real.pi))
    refine a2.congr_deriv ?_
    have hs : (1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2 ≠ 0 := by
      have := pow_pos (hden x) 2
      positivity
    have hs2 : 1 + (r * Real.sin x / (1 - r * Real.cos x)) ^ 2 ≠ 0 := by positivity
    have hpi := Real.pi_ne_zero
    have hsq := Real.sin_sq_add_cos_sq x
    simp only [Pi.div_apply] at *
    have e1 : 1 / (1 + (r * Real.sin x / (1 - r * Real.cos x)) ^ 2)
        = (1 - r * Real.cos x) ^ 2 / ((1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2) := by
      field_simp
    rw [e1]
    field_simp
    linear_combination (- r ^ 2) * hsq
  refine ⟨?_, ?_, ?_⟩
  · unfold pk
    exact (contDiff_const.add (contDiff_id.div_const _)).add
      ((Real.contDiff_arctan.comp ((contDiff_const.mul Real.contDiff_sin).div
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))
        fun x => (hden x).ne')).div_const _)
  · intro x
    rw [(hd x).deriv]
    have := pow_pos (hden x) 2
    have h2 : 0 < 1 - r ^ 2 := by nlinarith
    have := Real.pi_pos
    positivity
  · intro x
    have := Real.pi_ne_zero
    simp only [pk, Real.sin_add_two_pi, Real.cos_add_two_pi]
    field_simp
    ring

lemma pk_bound (r x : ℝ) : |pk r x - (1 / 2 + x / (2 * Real.pi))| ≤ 1 / 2 := by
  have h1 := Real.arctan_lt_pi_div_two (r * Real.sin x / (1 - r * Real.cos x))
  have h2 := Real.neg_pi_div_two_lt_arctan (r * Real.sin x / (1 - r * Real.cos x))
  have hp := Real.pi_pos
  simp only [pk, add_sub_cancel_left]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith

lemma pk_one {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) : pk 1 x = 1 := by
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ha : 1 * Real.sin x / (1 - 1 * Real.cos x) = Real.tan (Real.pi / 2 - x / 2) := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have e1 : Real.sin x = 2 * Real.sin (x/2) * Real.cos (x/2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have e2 : 1 - Real.cos x = 2 * Real.sin (x/2) ^ 2 := by
      have := Real.cos_sq_half x
      have := Real.sin_sq_add_cos_sq (x/2)
      linarith
    rw [one_mul, one_mul, e1, e2]
    field_simp
  rw [pk, ha, Real.arctan_tan (by linarith) (by linarith)]
  have := Real.pi_ne_zero
  field_simp
  ring

lemma pk_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 2 * Real.pi) : Tendsto (fun n => pk (r n) x) atTop (𝓝 1) := by
  have hc : Real.cos x ≠ 1 := by
    intro h
    rcases (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h with rfl
    exact lt_irrefl _ h0
  have : ContinuousAt (fun r => pk r x) 1 := by
    unfold pk
    have hne : 1 - 1 * Real.cos x ≠ 0 := by
      rw [one_mul]; exact sub_ne_zero.2 (Ne.symm hc)
    have h2 : ContinuousAt (fun r => r * Real.sin x / (1 - r * Real.cos x)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    exact continuousAt_const.add ((Real.continuous_arctan.continuousAt.comp h2).div_const _)
  have h3 := this.tendsto.comp hr
  rwa [pk_one h0 h1] at h3

lemma pk_L1 {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x in (0:ℝ)..(2 * Real.pi), |pk (r n) x - 1|) atTop (𝓝 0) := by
  have hp := Real.pi_pos
  have : Tendsto (fun n => ∫ x in (0:ℝ)..(2 * Real.pi), |pk (r n) x - 1|) atTop
      (𝓝 (∫ x in (0:ℝ)..(2 * Real.pi), (0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun n =>
        (((pk_ker (h0 n) (h1 n)).Es.continuous.sub continuous_const).abs).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by positivity)] at hx
      have h := abs_le.1 (pk_bound (r n) x)
      have h2 : 0 ≤ x / (2 * Real.pi) := div_nonneg hx.1.le (by positivity)
      have h3 : x / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).2 hx.2
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h.1, h.2]
    · exact intervalIntegrable_const
    · have : ∀ᵐ x : ℝ, x ≠ 2 * Real.pi := by
        simp [ae_iff]
      filter_upwards [this] with x hx hx2
      rw [uIoc_of_le (by positivity)] at hx2
      have := ((pk_tendsto hr hx2.1 (lt_of_le_of_ne hx2.2 hx)).sub_const 1).abs
      simpa using this
  simpa using this

end Swarm
