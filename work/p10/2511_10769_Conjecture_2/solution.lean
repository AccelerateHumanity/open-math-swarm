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

section Stmt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `A` is reductive: every closed `A`-invariant subspace `V` is reducing, i.e. `Vᗮ` is
`A`-invariant too (equivalently, `V` is invariant under the adjoint of `A`). -/
def IsReductive (A : H →L[ℂ] H) : Prop :=
  ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ x ∈ V, A x ∈ V) → ∀ x ∈ Vᗮ, A x ∈ Vᗮ

/-- `{A^t g : g ∈ G, t ∈ [0,L]}` is a semi-continuous frame for `H`: there are `0 < m ≤ M < ∞`
with `m ‖f‖² ≤ ∑_{g ∈ G} ∫_0^L |⟨f, A^t g⟩|² dt ≤ M ‖f‖²` for all `f`. The sum and the integrals
are taken in `[0,∞]`, so no convergence is presupposed. -/
def IsSemiContFrame (A : H →L[ℂ] H) (G : Set H) (L : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ f : H,
    ENNReal.ofReal (m * ‖f‖ ^ 2) ≤
        ∑' g : G, ∫⁻ t in Icc (0:ℝ) L, ‖⟪f, opPow A t (g : H)⟫_ℂ‖ₑ ^ 2 ∧
      ∑' g : G, ∫⁻ t in Icc (0:ℝ) L, ‖⟪f, opPow A t (g : H)⟫_ℂ‖ₑ ^ 2 ≤
        ENNReal.ofReal (M * ‖f‖ ^ 2)
end Stmt

/-- Conjecture 2 of "Dynamical Sampling: A Survey" (arXiv:2511.10769), which is Conjecture 5.6 of
Aldroubi, Huang, Petrosyan (arXiv:1801.10103). Let `A` be an invertible, normal and reductive
bounded operator on a separable complex Hilbert space `H`, and let `G ⊆ H` be countable. Then
`{A^t g}_{g ∈ G, t ∈ [0,1]}` is a semi-continuous frame for `H` if and only if
`{A^t g}_{g ∈ G, t ∈ [0,L]}` is a semi-continuous frame for `H` for every finite `L > 0`. -/
def Statement.{u} : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H),
    IsUnit A → IsStarNormal A → IsReductive A → ∀ G : Set H, G.Countable →
      (IsSemiContFrame A G 1 ↔ ∀ L : ℝ, 0 < L → IsSemiContFrame A G L)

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
      simp only [hc, mul_zero]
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
      simp only [pow_succ', mul_apply_eq_comp]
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
    · simpa using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1)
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
  change |Real.log ‖z‖| ≤ b at this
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
    rw [hr, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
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
  let P : C(spectrum ℂ A, ℂ) := ⟨fun z => p z, continuousOn_iff_continuous_domRestrict.1 hp⟩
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
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact congrArg (fun q : C(spectrum ℂ A, ℂ) => q z) hsum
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
    have h2 := congrArg (starRingEnd ℂ) this
    rw [inner_conj_symm, inner_conj_symm] at h2
    exact h2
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
      have hc : ContinuousOn (fun z => logN q.1 z - logN q.2 z) (spectrum ℂ A) := hc1.sub hc2
      rw [hμ (fun z => star (logN q.1 z - logN q.2 z) * (logN q.1 z - logN q.2 z))
        (hc.star.mul hc), cfc_mul (fun z => star (logN q.1 z - logN q.2 z)) (fun z => logN q.1 z - logN q.2 z) A hc.star hc, cfc_star (fun z => logN q.1 z - logN q.2 z), cfc_sub _ _ A hc1 hc2,
        ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [T]
    have hlim : Tendsto (fun q : ℕ × ℕ => ((‖T q.1 x - T q.2 x‖ ^ 2 : ℝ) : ℂ))
        (atTop ×ˢ atTop) (𝓝 (∫ z : spectrum ℂ A, (0:ℂ) ∂μ)) := by
      simp only [key]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2*M) * (2*M)) ?_ ?_
        (integrable_const _) ?_
      · refine Eventually.of_forall fun q => ?_
        have hc : ContinuousOn (fun z => logN q.1 z - logN q.2 z) (spectrum ℂ A) :=
          (logN_contOn hu q.1).sub (logN_contOn hu q.2)
        exact (continuousOn_iff_continuous_domRestrict.1 (hc.star.mul hc)).aestronglyMeasurable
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
    · exact fun n => (continuousOn_iff_continuous_domRestrict.1 (hcn n)).aestronglyMeasurable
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
  rw [dite_eq_left h]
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
  simp only [scalarPow, h0, ite_false, Complex.ofReal_one, one_mul]
  rw [Complex.exp_add, harg, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0),
    Complex.norm_mul_exp_arg_mul_I]
end B

section A
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma analytic_exp0 (S : H →L[ℂ] H) (z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => exp (z • S)) z :=
  AnalyticAt.comp (g := exp) (f := fun z : ℂ => z • S)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (z • S)) (analyticAt_id.smul analyticAt_const)

lemma cont_exp (S : H →L[ℂ] H) : Continuous (fun z : ℂ => exp (z • S)) :=
  continuous_iff_continuousAt.2 fun z => (analytic_exp0 S z).continuousAt

lemma analytic_exp (C : H →L[ℂ] K) (S : H →L[ℂ] H) (z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => C ∘L exp (z • S)) z :=
  AnalyticAt.comp (g := ContinuousLinearMap.compL ℂ H H K C) (f := fun z : ℂ => exp (z • S))
    (ContinuousLinearMap.analyticAt _ _) (analytic_exp0 S z)

lemma cont_orbit (C : H →L[ℂ] K) (S : H →L[ℂ] H) (f : H) :
    Continuous (fun t : ℝ => C (exp ((t : ℂ) • S) f)) := by
  have h := (cont_exp S).comp Complex.continuous_ofReal
  exact C.continuous.comp (h.clm_apply continuous_const)

/-- The operators that send the sequence `u` to a null sequence. -/
def nullOps (u : ℕ → H) : Submodule ℂ (H →L[ℂ] K) where
  carrier := {D | Tendsto (fun n => D (u n)) atTop (𝓝 0)}
  add_mem' := fun {a b} ha hb => by
    have := Tendsto.add ha hb
    simpa using this
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    have := Tendsto.const_smul ha c
    simpa using this

lemma isClosed_nullOps (u : ℕ → H) (hu : ∀ n, ‖u n‖ = 1) :
    IsClosed (nullOps (K := K) u : Set (H →L[ℂ] K)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro D D0 hD hlim
  change Tendsto (fun n => D0 (u n)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hlim (ε/2) (by linarith))
  have hk := hk k le_rfl
  have hDk : Tendsto (fun n => D k (u n)) atTop (𝓝 0) := hD k
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hDk (ε/2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖(D k - D0) (u n)‖ ≤ ‖D k - D0‖ * ‖u n‖ := (D k - D0).le_opNorm _
  rw [hu, mul_one, ← dist_eq_norm] at h2
  have h3 : D0 (u n) = D k (u n) - (D k - D0) (u n) := by simp
  rw [h3]
  exact (norm_sub_le _ _).trans_lt (by linarith)

lemma mem_all_aux {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (Z : Submodule ℂ E) (q : E →L[ℂ] Q)
    (hq : ∀ D, q D = 0 ↔ D ∈ Z) (F : ℂ → E) (hF : ∀ z, AnalyticAt ℂ F z) {L : ℝ} (hL : 0 < L)
    (h : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0:ℝ) L)), F t ∈ Z) (z : ℂ) : F z ∈ Z := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => (hF z).continuousAt
  have hGa : AnalyticOnNhd ℂ (fun z => q (F z)) univ := fun z _ =>
    AnalyticAt.comp (g := q) (f := F) (q.analyticAt _) (hF z)
  have hreal : EqOn (fun t : ℝ => q (F t)) (fun _ => 0) (Ioo 0 L) := by
    have hae : (fun t : ℝ => q (F t)) =ᵐ[volume.restrict (Ioo 0 L)] (fun _ => 0) := by
      have h' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self (a := (0:ℝ)) (b := L)) h
      filter_upwards [h'] with t ht
      exact (hq _).2 ht
    exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      ((q.continuous.comp (hFc.comp Complex.continuous_ofReal)).continuousOn) continuousOn_const
  have hfreq : ∃ᶠ z in 𝓝[≠] ((L/2 : ℝ) : ℂ), q (F z) = (fun _ => 0 : ℂ → Q) z := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (L/2)) (𝓝[≠] ((L/2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      intro h
      exact ht (Complex.ofReal_injective h)
    refine ht.frequently (Eventually.frequently ?_)
    have : Ioo (0:ℝ) L ∈ 𝓝 (L/2) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with t ht
    exact hreal ht
  have := AnalyticOnNhd.eq_of_frequently_eq hGa (fun z _ => analyticAt_const) hfreq
  exact (hq (F z)).1 (congrFun this z)

/-- An analytic curve that lies in a closed subspace on a real interval always lies in it. -/
lemma mem_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Submodule ℂ E) (hZ : IsClosed (Z : Set E))
    (F : ℂ → E) (hF : ∀ z, AnalyticAt ℂ F z) {L : ℝ} (hL : 0 < L)
    (h : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0:ℝ) L)), F t ∈ Z) (z : ℂ) : F z ∈ Z := by
  have := hZ
  exact mem_all_aux Z (Z.mkQ.mkContinuous 1 fun x => by
    simpa using Submodule.Quotient.norm_mk_le Z x) (fun D => Submodule.Quotient.mk_eq_zero Z)
    F hF hL h z

/-- Uniqueness step: if `C exp(tS) u_n → 0` for almost all `t ∈ [0,L]`, then for all `t`. -/
lemma null_all (C : H →L[ℂ] K) (S : H →L[ℂ] H) {L : ℝ} (hL : 0 < L) (u : ℕ → H)
    (hu : ∀ n, ‖u n‖ = 1)
    (h : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0:ℝ) L)),
      Tendsto (fun n => C (exp ((t : ℂ) • S) (u n))) atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => C (exp (z • S) (u n))) atTop (𝓝 0) :=
  mem_all (nullOps u) (isClosed_nullOps u hu) (fun z => C ∘L exp (z • S)) (analytic_exp C S)
    hL h z

/-- The energy of the orbit of `f` on `[0,L]`. -/
noncomputable def energy (C : H →L[ℂ] K) (S : H →L[ℂ] H) (L : ℝ) (f : H) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0:ℝ) L, ‖C (exp ((t : ℂ) • S) f)‖ₑ ^ 2

lemma bound_exp (C : H →L[ℂ] K) (S : H →L[ℂ] H) (L : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc (0:ℝ) L, ∀ f, ‖C (exp ((t : ℂ) • S) f)‖ₑ ^ 2 ≤
      ENNReal.ofReal (B * ‖f‖ ^ 2) := by
  have hc : Continuous (fun t : ℝ => ‖C ∘L exp ((t : ℂ) • S)‖) :=
    ((continuous_iff_continuousAt.2 fun z => (analytic_exp C S z).continuousAt).comp
      Complex.continuous_ofReal).norm
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).bddAbove_image hc.continuousOn
  refine ⟨(|b| + 1) ^ 2, by positivity, fun t ht f => ?_⟩
  have h1 : ‖C ∘L exp ((t : ℂ) • S)‖ ≤ |b| + 1 :=
    (hb (mem_image_of_mem _ ht)).trans (by linarith [le_abs_self b])
  have h2 : ‖C (exp ((t : ℂ) • S) f)‖ ≤ (|b| + 1) * ‖f‖ :=
    ((C ∘L exp ((t : ℂ) • S)).le_opNorm f).trans (by gcongr)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
  gcongr

lemma energy_upper (C : H →L[ℂ] K) (S : H →L[ℂ] H) (L : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f, energy C S L f ≤ ENNReal.ofReal (M * ‖f‖ ^ 2) := by
  obtain ⟨B, hB, h⟩ := bound_exp C S L
  refine ⟨B * (|L| + 1), by positivity, fun f => ?_⟩
  calc energy C S L f ≤ ∫⁻ t in Icc (0:ℝ) L, ENNReal.ofReal (B * ‖f‖ ^ 2) :=
        setLIntegral_mono measurable_const fun t ht => h t ht f
    _ = ENNReal.ofReal (B * ‖f‖ ^ 2) * ENNReal.ofReal L := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero]
    _ = ENNReal.ofReal (B * ‖f‖ ^ 2 * L) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : L ≤ |L| + 1 := by linarith [le_abs_self L]
        have h0 : 0 ≤ B * ‖f‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h0]

lemma energy_smul (C : H →L[ℂ] K) (S : H →L[ℂ] H) (L : ℝ) (c : ℝ) (hc : 0 ≤ c) (f : H) :
    energy C S L ((c : ℂ) • f) = ENNReal.ofReal (c ^ 2) * energy C S L f := by
  unfold energy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext t
  rw [map_smul, map_smul, eNorm_smul, mul_pow, ENNReal.ofReal_pow hc, ← ofReal_norm (c : ℂ)]
  simp [abs_of_nonneg hc]

theorem energy_lower (C : H →L[ℂ] K) (S : H →L[ℂ] H) {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (h : ∀ f, ENNReal.ofReal (m * ‖f‖ ^ 2) ≤ energy C S 1 f) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, ENNReal.ofReal (c * ‖f‖ ^ 2) ≤ energy C S L f := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0:ℝ) < (1/2) ^ n := fun n => by positivity
  choose v hv using fun n : ℕ => hcon ((1/2) ^ n) (hpos n)
  have hv0 : ∀ n, v n ≠ 0 := by
    intro n h0
    have := hv n
    simp [h0] at this
  let u : ℕ → H := fun n => ((‖v n‖⁻¹ : ℝ) : ℂ) • v n
  have hu : ∀ n, ‖u n‖ = 1 := by
    intro n
    have := norm_ne_zero_iff.2 (hv0 n)
    simp only [u, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ this
  have hE : ∀ n, energy C S L (u n) ≤ ENNReal.ofReal ((1/2) ^ n) := by
    intro n
    have hne := norm_ne_zero_iff.2 (hv0 n)
    rw [energy_smul _ _ _ _ (by positivity)]
    calc _ ≤ ENNReal.ofReal ((‖v n‖⁻¹) ^ 2) * ENNReal.ofReal ((1/2) ^ n * ‖v n‖ ^ 2) := by
          gcongr; exact (hv n).le
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hmeas : ∀ n, Measurable (fun t : ℝ => ‖C (exp ((t : ℂ) • S) (u n))‖ₑ ^ 2) := fun n =>
    ((cont_orbit C S (u n)).eNorm.measurable.pow_const 2)
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0:ℝ) L)),
      Tendsto (fun n => C (exp ((t : ℂ) • S) (u n))) atTop (𝓝 0) := by
    have hfin : ∫⁻ t in Icc (0:ℝ) L, ∑' n, ‖C (exp ((t : ℂ) • S) (u n))‖ₑ ^ 2 ≠ ∞ := by
      rw [lintegral_tsum fun n => (hmeas n).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hpos n).le) (summable_geometric_two)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfin] with t ht
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have h2 := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp h1
    simp only [Function.comp_def] at h2
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun n => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hall := null_all C S hL u hu hae
  obtain ⟨B, hB, hbd⟩ := bound_exp C S 1
  have hlim : Tendsto (fun n => energy C S 1 (u n)) atTop (𝓝 (∫⁻ t in Icc (0:ℝ) 1, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal B) hmeas ?_ ?_ ?_
    · intro n
      refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht => ?_)
      simpa [hu n] using hbd t ht (u n)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    · refine Eventually.of_forall fun t => ?_
      have := (tendsto_zero_iff_eNorm_tendsto_zero.1 (hall t))
      simpa using ENNReal.Tendsto.pow (n := 2) this
  rw [lintegral_zero] at hlim
  have : ENNReal.ofReal m ≤ 0 := ge_of_tendsto' hlim fun n => by simpa [hu n] using h (u n)
  simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  linarith
end A

section C
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Cauchy-Schwarz on `[0,h] ⊆ [0,1]`. -/
lemma cs_interval (φ : ℝ → ℂ) (hφ : Continuous φ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ‖∫ t in (0:ℝ)..h, φ t‖ₑ ^ 2 ≤ ∫⁻ t in Icc (0:ℝ) 1, ‖φ t‖ₑ ^ 2 := by
  have hm : Measurable (fun t => ‖φ t‖ₑ) := hφ.eNorm.measurable
  have e1 : ‖∫ t in (0:ℝ)..h, φ t‖ₑ ≤ ∫⁻ t in Icc (0:ℝ) 1, ‖φ t‖ₑ := by
    rw [intervalIntegral.integral_of_le h0.le]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right h1)))
  have e2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (0:ℝ) 1))
    Real.HolderConjugate.two_two hm.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at e2
  have e3 := e1.trans e2
  calc _ ≤ ((∫⁻ t in Icc (0:ℝ) 1, ‖φ t‖ₑ ^ (2:ℝ)) ^ (1/2:ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

lemma exists_unit (S : H →L[ℂ] H) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ IsUnit (∫ t in (0:ℝ)..h, exp ((t : ℂ) • S)) := by
  have hc : Continuous (fun t : ℝ => exp ((t : ℂ) • S)) :=
    (cont_exp S).comp Complex.continuous_ofReal
  have h0 : exp (((0:ℝ) : ℂ) • S) = 1 := by simp
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) (1/2) (by norm_num)
  let h : ℝ := min 1 (δ/2)
  have hh : 0 < h := lt_min one_pos (by linarith)
  refine ⟨h, hh, min_le_left _ _, ?_⟩
  set T := ∫ t in (0:ℝ)..h, exp ((t : ℂ) • S) with hT
  have e1 : T - (h : ℝ) • (1 : H →L[ℂ] H) = ∫ t in (0:ℝ)..h, (exp ((t : ℂ) • S) - 1) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero]
  have e2 : ‖T - (h : ℝ) • (1 : H →L[ℂ] H)‖ ≤ 1/2 * |h - 0| := by
    rw [e1]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le hh.le] at ht
    have hlt : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      have := min_le_right 1 (δ/2)
      linarith [ht.2]
    have := hd hlt
    rw [h0, dist_eq_norm] at this
    exact this.le
  rw [sub_zero, abs_of_pos hh] at e2
  have e3 : ‖1 - (h⁻¹ : ℝ) • T‖ < 1 := by
    have : 1 - (h⁻¹ : ℝ) • T = -((h⁻¹ : ℝ) • (T - (h : ℝ) • (1 : H →L[ℂ] H))) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc h⁻¹ * _ ≤ h⁻¹ * (1/2 * h) := by gcongr
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have e4 : IsUnit ((h⁻¹ : ℝ) • T) := by
    have := isUnit_one_sub_of_norm_lt_one e3
    rwa [sub_sub_cancel] at this
  have e5 : T = (algebraMap ℝ (H →L[ℂ] H) h) * ((h⁻¹ : ℝ) • T) := by
    rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  rw [e5]
  exact ((isUnit_iff_ne_zero.2 hh.ne').map (algebraMap ℝ (H →L[ℂ] H))).mul e4

/-- If the orbit system is Bessel on `[0,1]` then `G` is Bessel. -/
lemma bessel (S : H →L[ℂ] H) (G : Set H) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ f, ∑' g : G, ∫⁻ t in Icc (0:ℝ) 1, ‖⟪(g : H), exp ((t : ℂ) • S) f⟫_ℂ‖ₑ ^ 2 ≤
      ENNReal.ofReal (M * ‖f‖ ^ 2)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ f, ∑' g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 ≤ ENNReal.ofReal (b * ‖f‖ ^ 2) := by
  obtain ⟨h, h0, h1, hu⟩ := exists_unit S
  obtain ⟨U, hU⟩ := hu
  have hc : Continuous (fun t : ℝ => exp ((t : ℂ) • S)) :=
    (cont_exp S).comp Complex.continuous_ofReal
  refine ⟨M * ‖((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ ^ 2, by positivity, fun f => ?_⟩
  set y := ((U⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) f with hy
  have hf : f = ∫ t in (0:ℝ)..h, exp ((t : ℂ) • S) y := by
    rw [← ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _), ← hU, hy,
      ← mul_apply_eq_comp, Units.mul_inv]
    rfl
  have hg : ∀ g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 ≤
      ∫⁻ t in Icc (0:ℝ) 1, ‖⟪(g : H), exp ((t : ℂ) • S) y⟫_ℂ‖ₑ ^ 2 := by
    intro g
    have hcy : Continuous (fun t : ℝ => exp ((t : ℂ) • S) y) := hc.clm_apply continuous_const
    have : ⟪(g : H), f⟫_ℂ = ∫ t in (0:ℝ)..h, ⟪(g : H), exp ((t : ℂ) • S) y⟫_ℂ := by
      conv_lhs => rw [hf]
      exact ((innerSL ℂ (g : H)).intervalIntegral_comp_comm (hcy.intervalIntegrable _ _)).symm
    rw [this]
    exact cs_interval _ (continuous_const.inner hcy) h0 h1
  refine (tsum_le_tsum hg).trans ((hB y).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc, ← mul_pow]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

/-- The analysis operator of a Bessel system. -/
lemma exists_analysis (G : Set H) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ f, ∑' g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 ≤ ENNReal.ofReal (b * ‖f‖ ^ 2)) :
    ∃ C : H →L[ℂ] lp (fun _ : G => ℂ) 2, ∀ f, ‖C f‖ₑ ^ 2 = ∑' g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 := by
  have h2 : (0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
  have heq : ∀ f, ∀ g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 = ENNReal.ofReal (‖⟪(g : H), f⟫_ℂ‖ ^ 2) :=
    fun f g => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hs : ∀ f, Summable (fun g : G => ‖⟪(g : H), f⟫_ℂ‖ ^ 2) := by
    intro f
    have h3 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h f)
    simp only [heq] at h3
    have h4 := ENNReal.summable_toReal h3
    refine h4.congr fun g => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hmem : ∀ f, Memℓp (fun g : G => ⟪(g : H), f⟫_ℂ) 2 := fun f =>
    memℓp_gen (by simpa using hs f)
  let C₀ : H →ₗ[ℂ] lp (fun _ : G => ℂ) 2 :=
    { toFun := fun f => ⟨fun g => ⟪(g : H), f⟫_ℂ, hmem f⟩
      map_add' := fun x y => by ext g; simp [inner_add_right]
      map_smul' := fun c x => by ext g; simp [inner_smul_right] }
  have hn : ∀ f, ‖C₀ f‖ ^ 2 = ∑' g : G, ‖⟪(g : H), f⟫_ℂ‖ ^ 2 := by
    intro f
    have := lp.norm_rpow_eq_tsum h2 (C₀ f)
    simpa [C₀] using this
  have he : ∀ f, ‖C₀ f‖ₑ ^ 2 = ∑' g : G, ‖⟪(g : H), f⟫_ℂ‖ₑ ^ 2 := by
    intro f
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hn,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs f)]
    exact tsum_congr fun g => (heq f g).symm
  refine ⟨C₀.mkContinuous (Real.sqrt b) fun f => ?_, he⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hb]
  have h5 := h f
  rw [← he, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5

/-- The main theorem; reductivity and separability are not needed. -/
theorem main (A : H →L[ℂ] H) (hu : IsUnit A) (hA : IsStarNormal A) (G : Set H)
    (hG : G.Countable) (h1 : IsSemiContFrame A G 1) (L : ℝ) (hL : 0 < L) :
    IsSemiContFrame A G L := by
  have := hG.to_subtype
  obtain ⟨B, hB⟩ := exists_log A hA hu
  let S : H →L[ℂ] H := star B
  have hinner : ∀ (f g : H) (t : ℝ),
      ‖⟪f, opPow A t g⟫_ℂ‖ₑ = ‖⟪g, exp ((t : ℂ) • S) f⟫_ℂ‖ₑ := by
    intro f g t
    rw [(isPower_opPow A hA hu t).unique hA (hB t)]
    have hst : exp ((t : ℂ) • S) = star (exp ((t : ℂ) • B)) := by
      rw [star_exp, star_smul]; simp [S]
    rw [hst, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
  obtain ⟨m, M, hm, hmM, hfr⟩ := h1
  simp only [hinner] at hfr
  obtain ⟨b, hb, hbes⟩ := bessel S G (hm.le.trans hmM) (fun f => (hfr f).2)
  obtain ⟨C, hC⟩ := exists_analysis G hb hbes
  have hen : ∀ (L : ℝ) (f : H), ∑' g : G, ∫⁻ t in Icc (0:ℝ) L,
      ‖⟪(g : H), exp ((t : ℂ) • S) f⟫_ℂ‖ₑ ^ 2 = energy C S L f := by
    intro L f
    have hcy : Continuous (fun t : ℝ => exp ((t : ℂ) • S) f) :=
      ((cont_exp S).comp Complex.continuous_ofReal).clm_apply continuous_const
    unfold energy
    simp only [hC]
    refine (lintegral_tsum fun g => ?_).symm
    exact ((continuous_const.inner hcy).eNorm.measurable.pow_const 2).aemeasurable
  obtain ⟨c, hc, hlow⟩ := energy_lower C S hL hm (fun f => by rw [← hen]; exact (hfr f).1)
  obtain ⟨M', hM', hup⟩ := energy_upper C S L
  refine ⟨c, max c M', hc, le_max_left _ _, fun f => ?_⟩
  simp only [hinner, hen]
  refine ⟨hlow f, (hup f).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  gcongr
  exact le_max_right _ _
end C

theorem solution : Statement := by
  intro H _ _ _ _ A hu hA _ G hG
  exact ⟨fun h L hL => main A hu hA G hG h L hL, fun h => h 1 one_pos⟩

end Swarm
