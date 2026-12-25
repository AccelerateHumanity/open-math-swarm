import Mathlib
namespace Swarm
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set NormedSpace
open scoped ENNReal InnerProductSpace

/-- The branch of the argument used in the source paper: values in `[-π, π)`. -/
noncomputable def argBranch (z : ℂ) : ℝ := if z.arg = Real.pi then -Real.pi else z.arg

/-- The scalar power `z^t = exp (t (ln |z| + i arg z))`, `arg z ∈ [-π, π)`, with `0^0 = 1` and
`0^t = 0` for `t ≠ 0`. -/
noncomputable def scalarPow (z : ℂ) (t : ℝ) : ℂ :=
  if z = 0 then (if t = 0 then 1 else 0)
  else Complex.exp (t * (Real.log ‖z‖ + argBranch z * Complex.I))

section Defs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `μ` is the scalar spectral measure of the normal operator `A` at the vector `f`, i.e.
`μ(Δ) = ⟨E(Δ) f, f⟩` for the spectral measure `E` of `A`: the finite Borel measure on the
spectrum with `∫ p dμ = ⟨p(A) f, f⟩` for all continuous `p` (Riesz-Markov-Kakutani). -/
def IsSpectralMeasure (A : H →L[ℂ] H) (f : H) (μ : Measure (spectrum ℂ A)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ p : ℂ → ℂ, ContinuousOn p (spectrum ℂ A) →
    ∫ z : spectrum ℂ A, p z ∂μ = ⟪f, cfc p A f⟫_ℂ

/-- `P` is the operator `A^t` of the Borel functional calculus of `A`:
`⟨P f, f⟩ = ∫ z^t dμ_f(z)` for every `f`, with `μ_f` the scalar spectral measure of `A` at `f`. -/
def IsPower (A : H →L[ℂ] H) (t : ℝ) (P : H →L[ℂ] H) : Prop :=
  ∀ (f : H) (μ : Measure (spectrum ℂ A)), IsSpectralMeasure A f μ →
    ⟪f, P f⟫_ℂ = ∫ z : spectrum ℂ A, scalarPow z t ∂μ

open Classical in
/-- The operator `A^t`. For normal invertible `A` it exists and is unique, see
`isPower_opPow` and `IsPower.unique` below. -/
noncomputable def opPow (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  if h : ∃ P, IsPower A t P then h.choose else 0
end Defs

section Scalar

/-- the logarithm belonging to `argBranch` -/
noncomputable def logB (z : ℂ) : ℂ := Real.log ‖z‖ + argBranch z * Complex.I

/-- cut-off -/
noncomputable def chi (n : ℕ) (z : ℂ) : ℝ := min 1 (n * (‖z‖ + z.re))

/-- continuous approximations of `logB` -/
noncomputable def logN (n : ℕ) (z : ℂ) : ℂ :=
  Real.log ‖z‖ + ((-Real.pi + (argBranch z + Real.pi) * chi n z : ℝ) : ℂ) * Complex.I

lemma argBranch_bd (z : ℂ) : 0 ≤ argBranch z + Real.pi ∧ argBranch z + Real.pi ≤ 2 * Real.pi := by
  unfold argBranch
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  have := Real.pi_pos
  split_ifs <;> constructor <;> linarith

lemma chi_bd (n : ℕ) (z : ℂ) : 0 ≤ chi n z ∧ chi n z ≤ 1 := by
  have h : 0 ≤ ‖z‖ + z.re := by
    have := (abs_le.1 (Complex.abs_re_le_norm z)).1
    linarith
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

lemma chi_cont (n : ℕ) : Continuous (chi n) := by
  unfold chi
  have := Complex.continuous_re
  fun_prop

lemma not_slit {z : ℂ} (h0 : z ≠ 0) (hz : z ∉ Complex.slitPlane) :
    argBranch z = -Real.pi ∧ ‖z‖ + z.re = 0 := by
  have ha : z.arg = Real.pi := by
    by_contra h
    exact hz (Complex.mem_slitPlane_iff_arg.2 ⟨h, h0⟩)
  refine ⟨by simp [argBranch, ha], ?_⟩
  obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 ha
  have : z = (z.re : ℂ) := Complex.ext rfl (by simp [h2])
  rw [this, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonpos h1.le]
  ring

lemma logN_cont (n : ℕ) {z : ℂ} (h0 : z ≠ 0) : ContinuousAt (logN n) z := by
  have hprod : ContinuousAt (fun z => (argBranch z + Real.pi) * chi n z) z := by
    by_cases hz : z ∈ Complex.slitPlane
    · have h1 : ContinuousAt argBranch z := by
        refine (Complex.continuousAt_arg hz).congr ?_
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
        simp [argBranch, (Complex.mem_slitPlane_iff_arg.1 hw).1]
      exact (h1.add continuousAt_const).mul (chi_cont n).continuousAt
    · obtain ⟨h1, h2⟩ := not_slit h0 hz
      have hc : chi n z = 0 := by simp [chi, h2]
      have ht : Tendsto (fun w => 2 * Real.pi * chi n w) (𝓝 z) (𝓝 0) := by
        have := ((chi_cont n).tendsto z).const_mul (2 * Real.pi)
        rwa [hc, mul_zero] at this
      unfold ContinuousAt
      rw [hc, mul_zero]
      refine squeeze_zero (fun w => mul_nonneg (argBranch_bd w).1 (chi_bd n w).1) (fun w => ?_) ht
      exact mul_le_mul_of_nonneg_right (argBranch_bd w).2 (chi_bd n w).1
  have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
    continuous_norm.continuousAt.log (norm_ne_zero_iff.2 h0)
  unfold logN
  exact (Complex.continuous_ofReal.continuousAt.comp hlog).add
    ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add hprod)).mul
      continuousAt_const)

lemma logN_tendsto {z : ℂ} (h0 : z ≠ 0) :
    Tendsto (fun n => logN n z) atTop (𝓝 (logB z)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z ∈ Complex.slitPlane
  · have hp : 0 < ‖z‖ + z.re := by
      rcases Complex.mem_slitPlane_iff.1 hz with h | h
      · positivity
      · have := (abs_lt.1 (Complex.abs_re_lt_norm.2 h)).1
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (‖z‖ + z.re))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : chi n z = 1 := by
      refine min_eq_left ?_
      have h1 : 1 / (‖z‖ + z.re) ≤ n := hN.le.trans (by exact_mod_cast hn)
      exact (div_le_iff₀ hp).1 h1
    simp [logN, logB, hc]
  · refine Eventually.of_forall fun n => ?_
    simp [logN, logB, (not_slit h0 hz).1]

lemma logN_bound (n : ℕ) (z : ℂ) : ‖logN n z‖ ≤ |Real.log ‖z‖| + 3 * Real.pi := by
  unfold logN
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := argBranch_bd z
  have h2 := chi_bd n z
  have h3 : (argBranch z + Real.pi) * chi n z ≤ 2 * Real.pi * 1 :=
    mul_le_mul h1.2 h2.2 h2.1 (by positivity)
  have h4 := mul_nonneg h1.1 h2.1
  have := Real.pi_pos
  gcongr
  rw [abs_le]
  constructor <;> linarith

lemma logB_meas : Measurable logB := by
  have h1 : Measurable argBranch :=
    Measurable.ite (Complex.measurable_arg (measurableSet_singleton _)) measurable_const
      Complex.measurable_arg
  unfold logB
  exact (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)).add
    ((Complex.measurable_ofReal.comp h1).mul_const _)
end Scalar

section B
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma strong_exp (T : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (M : ℝ) (hM : ∀ n, ‖T n‖ ≤ M)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (B x))) (x : H) :
    Tendsto (fun n => exp (T n) x) atTop (𝓝 (exp B x)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpow : ∀ k : ℕ, Tendsto (fun n => (T n ^ k) x) atTop (𝓝 ((B ^ k) x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      rw [tendsto_iff_norm_sub_tendsto_zero] at ih ⊢
      have h2 := tendsto_iff_norm_sub_tendsto_zero.1 (h ((B ^ k) x))
      have h3 := (ih.const_mul M).add h2
      rw [mul_zero, add_zero] at h3
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h3
      have : T n ((T n ^ k) x) - B ((B ^ k) x)
          = T n ((T n ^ k) x - (B ^ k) x) + (T n ((B ^ k) x) - B ((B ^ k) x)) := by
        rw [map_sub]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact (T n).le_of_opNorm_le (hM n) _
  have hexp : ∀ D : H →L[ℂ] H, exp D x = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (D ^ k) x := by
    intro D
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D
    have h2 := (ContinuousLinearMap.apply ℂ H x).hasSum h1
    simpa using h2.tsum_eq.symm
  simp only [hexp]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => (M ^ k / k.factorial) * ‖x‖)
    ((Real.summable_pow_div_factorial M).mul_right _) (fun k => (hpow k).const_smul _) ?_
  refine Eventually.of_forall fun n k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_mul_eq_mul_div, div_eq_inv_mul]
  gcongr
  refine ((T n ^ k).le_opNorm x).trans ?_
  gcongr
  have hp : ‖T n ^ k‖ ≤ ‖T n‖ ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' _ hk
  exact hp.trans (by gcongr; exact hM n)

lemma spec_ne_zero {A : H →L[ℂ] H} (hu : IsUnit A) {z : ℂ} (hz : z ∈ spectrum ℂ A) : z ≠ 0 := by
  rintro rfl
  exact (spectrum.zero_notMem ℂ hu) hz

lemma logN_contOn {A : H →L[ℂ] H} (hu : IsUnit A) (n : ℕ) :
    ContinuousOn (logN n) (spectrum ℂ A) := fun _ hz =>
  (logN_cont n (spec_ne_zero hu hz)).continuousWithinAt

lemma logN_unif {A : H →L[ℂ] H} (hu : IsUnit A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ z ∈ spectrum ℂ A, ‖logN n z‖ ≤ M := by
  have hc : ContinuousOn (fun z : ℂ => |Real.log ‖z‖|) (spectrum ℂ A) := fun z hz =>
    ((continuous_norm.continuousAt.log
      (norm_ne_zero_iff.2 (spec_ne_zero hu hz))).abs).continuousWithinAt
  obtain ⟨b, hb⟩ := (spectrum.isCompact A).bddAbove_image hc
  refine ⟨|b| + 3 * Real.pi, by positivity, fun n z hz => (logN_bound n z).trans ?_⟩
  have := hb (mem_image_of_mem _ hz)
  have h2 := le_abs_self b
  simp only at this
  linarith

/-- Scalar spectral measures exist. -/
theorem exists_spectralMeasure (A : H →L[ℂ] H) (hA : IsStarNormal A) (f : H) :
    ∃ μ, IsSpectralMeasure A f μ := by
  let toC : C(spectrum ℂ A, ℝ) → C(spectrum ℂ A, ℂ) := fun p =>
    ⟨fun z => (p z : ℂ), Complex.continuous_ofReal.comp p.continuous⟩
  let Λ₀ : CompactlySupportedContinuousMap (spectrum ℂ A) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => (⟪f, cfcHom hA (toC p) f⟫_ℂ).re
      map_add' := fun p q => by
        have : toC (p + q : CompactlySupportedContinuousMap (spectrum ℂ A) ℝ)
            = toC p + toC q := by ext z; simp [toC]
        rw [this, map_add]; simp [inner_add_right]
      map_smul' := fun c p => by
        have : toC (c • p : CompactlySupportedContinuousMap (spectrum ℂ A) ℝ)
            = (c : ℂ) • toC p := by ext z; simp [toC]
        rw [this, map_smul]; simp [inner_smul_right] }
  have hpos : ∀ p : C(spectrum ℂ A, ℝ), (∀ z, 0 ≤ p z) → 0 ≤ (⟪f, cfcHom hA (toC p) f⟫_ℂ).re := by
    intro p hp
    let r : C(spectrum ℂ A, ℝ) := ⟨fun z => Real.sqrt (p z), p.continuous.sqrt⟩
    have hr : toC p = star (toC r) * toC r := by
      ext z
      simp only [toC, r, ContinuousMap.coe_mk, ContinuousMap.mul_apply, ContinuousMap.star_apply,
        RCLike.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp z)]
    rw [hr, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ)
  let Λ : CompactlySupportedContinuousMap (spectrum ℂ A) ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ Λ₀ (fun p hp => hpos p (fun z => hp z))
  let μ := RealRMK.rieszMeasure Λ
  have hμ : ∀ p : C(spectrum ℂ A, ℝ), ∫ z, p z ∂μ = (⟪f, cfcHom hA (toC p) f⟫_ℂ).re := fun p =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv p)
  have hfin : IsFiniteMeasure μ :=
    ⟨by simpa using (isCompact_univ (X := spectrum ℂ A)).measure_lt_top (μ := μ)⟩
  refine ⟨μ, hfin, fun p hp => ?_⟩
  let P : C(spectrum ℂ A, ℂ) := ⟨fun z => p z, continuousOn_iff_continuous_restrict.1 hp⟩
  have hcfc : cfc p A = cfcHom hA P := cfc_apply p A hA hp
  let R : C(spectrum ℂ A, ℝ) := ⟨fun z => (p z).re, Complex.continuous_re.comp P.continuous⟩
  let J : C(spectrum ℂ A, ℝ) := ⟨fun z => (p z).im, Complex.continuous_im.comp P.continuous⟩
  have hreal : ∀ q : C(spectrum ℂ A, ℝ), ((∫ z, q z ∂μ : ℝ) : ℂ) = ⟪f, cfcHom hA (toC q) f⟫_ℂ := by
    intro q
    rw [hμ]
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    have hs : star (cfcHom hA (toC q)) = cfcHom hA (toC q) := by
      rw [← map_star]; congr 1; ext z; simp [toC]
    have h1 : ⟪f, cfcHom hA (toC q) f⟫_ℂ = ⟪cfcHom hA (toC q) f, f⟫_ℂ := by
      conv_lhs => rw [← hs, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 := congrArg Complex.im h1
    rw [← inner_conj_symm (cfcHom hA (toC q) f) f, Complex.conj_im] at h2
    linarith
  have hsum : P = toC R + Complex.I • toC J := by
    ext z
    simp only [P, R, J, toC, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hint : ∀ q : C(spectrum ℂ A, ℂ), Integrable (fun z => q z) μ := fun q =>
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ z : spectrum ℂ A, p z ∂μ = ∫ z, (toC R z + Complex.I * toC J z) ∂μ := by
        congr 1; ext z; exact congrArg (fun q : C(spectrum ℂ A, ℂ) => q z) hsum
    _ = ∫ z, toC R z ∂μ + Complex.I * ∫ z, toC J z ∂μ := by
        rw [integral_add (hint _) ((hint _).const_mul _), integral_const_mul]
    _ = ((∫ z, R z ∂μ : ℝ) : ℂ) + Complex.I * ((∫ z, J z ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, ← integral_complex_ofReal]; rfl
    _ = ⟪f, cfc p A f⟫_ℂ := by
        rw [hreal, hreal, hcfc, hsum, map_add, map_smul]
        simp [inner_add_right, inner_smul_right]

theorem IsPower.unique {A : H →L[ℂ] H} (hA : IsStarNormal A) {t : ℝ} {P Q : H →L[ℂ] H}
    (hP : IsPower A t P) (hQ : IsPower A t Q) : P = Q := by
  have : (P : H →ₗ[ℂ] H) = Q := by
    rw [← ext_inner_map]
    intro f
    obtain ⟨μ, hμ⟩ := exists_spectralMeasure A hA f
    have := (hP f μ hμ).trans (hQ f μ hμ).symm
    rw [← inner_conj_symm, ← inner_conj_symm (Q f) f]
    exact congrArg _ this
  ext f
  exact congrArg (fun T : H →ₗ[ℂ] H => T f) this

/-- For normal invertible `A` there is a bounded `B` with `A^t = exp(tB)` for all real `t`. -/
theorem exists_log (A : H →L[ℂ] H) (hA : IsStarNormal A) (hu : IsUnit A) :
    ∃ B : H →L[ℂ] H, ∀ t : ℝ, IsPower A t (exp ((t : ℂ) • B)) := by
  obtain ⟨M, hM0, hM⟩ := logN_unif hu
  let T : ℕ → H →L[ℂ] H := fun n => cfc (logN n) A
  have hTn : ∀ n, ‖T n‖ ≤ M := fun n => norm_cfc_le hM0 (hM n)
  have hcau : ∀ x, CauchySeq (fun n => T n x) := by
    intro x
    obtain ⟨μ, hfin, hμ⟩ := exists_spectralMeasure A hA x
    have key : ∀ q : ℕ × ℕ, ((‖T q.1 x - T q.2 x‖ ^ 2 : ℝ) : ℂ)
        = ∫ z : spectrum ℂ A, star (logN q.1 z - logN q.2 z) * (logN q.1 z - logN q.2 z) ∂μ := by
      intro q
      have hc1 := logN_contOn hu q.1
      have hc2 := logN_contOn hu q.2
      have hc := hc1.sub hc2
      rw [hμ (fun z => star (logN q.1 z - logN q.2 z) * (logN q.1 z - logN q.2 z))
        (hc.star.mul hc), cfc_mul _ _ A hc.star hc, cfc_star, cfc_sub _ _ A hc1 hc2,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [T]
    have hlim : Tendsto (fun q : ℕ × ℕ => ((‖T q.1 x - T q.2 x‖ ^ 2 : ℝ) : ℂ))
        (atTop ×ˢ atTop) (𝓝 (∫ z : spectrum ℂ A, (0:ℂ) ∂μ)) := by
      simp only [key]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2*M) * (2*M)) ?_ ?_
        (integrable_const _) ?_
      · refine Eventually.of_forall fun q => ?_
        have hc := (logN_contOn hu q.1).sub (logN_contOn hu q.2)
        exact (continuousOn_iff_continuous_restrict.1 (hc.star.mul hc)).aestronglyMeasurable
      · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
        have h1 : ‖logN q.1 z - logN q.2 z‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hM q.1 z z.2, hM q.2 z z.2])
        rw [norm_mul, norm_star]
        gcongr
      · refine Eventually.of_forall fun z => ?_
        have h1 := logN_tendsto (spec_ne_zero hu z.2)
        have h2 := (h1.comp tendsto_fst).sub (h1.comp (tendsto_snd (f := atTop (α := ℕ))))
        rw [sub_self] at h2
        have h3 := h2.star.mul h2
        simpa using h3
    rw [integral_zero] at hlim
    have h4 : Tendsto (fun q : ℕ × ℕ => ‖T q.1 x - T q.2 x‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      have := (Complex.continuous_re.tendsto _).comp hlim
      simpa [Function.comp_def, ← Complex.ofReal_pow] using this
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4
    simpa [Function.comp_def, dist_eq_norm, Real.sqrt_sq] using h5
  choose b hb using fun x => cauchySeq_tendsto_of_complete (hcau x)
  let B : H →L[ℂ] H := ContinuousLinearMap.ofTendstoOfBoundedRange b T (tendsto_pi_nhds.2 hb)
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨n, rfl⟩; exact hTn n⟩)
  have hB : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (B x)) := hb
  refine ⟨B, fun t f μ hμ => ?_⟩
  obtain ⟨hfin, hμ⟩ := hμ
  have hexp : ∀ n, exp ((t : ℂ) • T n) = cfc (fun z => Complex.exp ((t : ℂ) * logN n z)) A := by
    intro n
    have hc := logN_contOn hu n
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := (t : ℂ) • T n)
      (by rw [← cfc_const_mul (t : ℂ) _ A hc]; exact cfc_predicate _ _),
      ← cfc_const_mul (t : ℂ) _ A hc]
    exact (cfc_comp' Complex.exp (fun z => (t : ℂ) * logN n z) A
      Complex.continuous_exp.continuousOn (continuousOn_const.mul hc) hA).symm
  have h1 := strong_exp (fun n => (t : ℂ) • T n) ((t : ℂ) • B) (|t| * M)
    (fun n => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hTn n) (abs_nonneg _))
    (fun x => (hB x).const_smul (t : ℂ)) f
  have h2 : Tendsto (fun n => ⟪f, exp ((t : ℂ) • T n) f⟫_ℂ) atTop
      (𝓝 ⟪f, exp ((t : ℂ) • B) f⟫_ℂ) := tendsto_const_nhds.inner h1
  have h3 : Tendsto (fun n => ⟪f, exp ((t : ℂ) • T n) f⟫_ℂ) atTop
      (𝓝 (∫ z : spectrum ℂ A, scalarPow z t ∂μ)) := by
    have hcn : ∀ n, ContinuousOn (fun z => Complex.exp ((t : ℂ) * logN n z)) (spectrum ℂ A) :=
      fun n => Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (logN_contOn hu n))
    simp only [hexp, ← hμ _ (hcn _)]
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|t| * M)) ?_
      (integrable_const _) ?_ ?_
    · exact fun n => (continuousOn_iff_continuous_restrict.1 (hcn n)).aestronglyMeasurable
    · refine fun n => Eventually.of_forall fun z => ?_
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM n z z.2) (abs_nonneg _)
    · refine Eventually.of_forall fun z => ?_
      have h0 := spec_ne_zero hu z.2
      have := (Complex.continuous_exp.tendsto _).comp ((logN_tendsto h0).const_mul (t : ℂ))
      simpa [scalarPow, h0, logB, Function.comp_def] using this
  exact tendsto_nhds_unique h2 h3

/-- For normal invertible `A` the operator `opPow A t` is `A^t`. -/
theorem isPower_opPow (A : H →L[ℂ] H) (hA : IsStarNormal A) (hu : IsUnit A) (t : ℝ) :
    IsPower A t (opPow A t) := by
  obtain ⟨B, hB⟩ := exists_log A hA hu
  have h : ∃ P, IsPower A t P := ⟨_, hB t⟩
  unfold opPow
  rw [dif_pos h]
  exact h.choose_spec

/-- Sanity check: `A^1 = A`. -/
theorem opPow_one (A : H →L[ℂ] H) (hA : IsStarNormal A) (hu : IsUnit A) : opPow A 1 = A := by
  refine (isPower_opPow A hA hu 1).unique hA fun f μ hμ => ?_
  have h := hμ.2 (fun z => z) continuousOn_id
  rw [cfc_id' ℂ A] at h
  rw [← h]
  congr 1
  ext z
  have h0 := spec_ne_zero hu z.2
  have hn : (‖(z:ℂ)‖ : ℂ) ≠ 0 := by simpa using h0
  have harg : Complex.exp (argBranch z * Complex.I) = Complex.exp ((z:ℂ).arg * Complex.I) := by
    unfold argBranch
    split_ifs with ha
    · rw [ha]; simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    · rfl
  simp only [scalarPow, h0, if_false, Complex.ofReal_one, one_mul]
  rw [Complex.exp_add, harg, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0),
    Complex.norm_mul_exp_arg_mul_I]
end B
end Swarm
