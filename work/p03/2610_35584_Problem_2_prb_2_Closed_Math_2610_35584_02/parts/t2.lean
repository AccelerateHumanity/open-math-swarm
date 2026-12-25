import Mathlib

namespace Swarm

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

def Rem (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop := ∀ h, ∀ᵐ x ∂μ, ‖ψ (x + h) - ψ x - G x h‖ₑ ≤
    ‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ
noncomputable def modN {V : Type*} [NormedAddCommGroup V] (p : ℝ) (f : X → V) (h : X) : ℝ≥0∞ :=
  ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p ∂μ
def WG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop :=
  LocallyIntegrable ψ μ ∧ LocallyIntegrable G μ ∧
    ∀ φ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ v : X,
      ∫ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * ψ x ∂μ = - ∫ x, ((φ x : ℝ) : ℂ) * G x v ∂μ
noncomputable def PG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : X → X →L[ℝ] ℂ :=
  fun x => ((starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ)) • G x
noncomputable def tot  {V : Type*} [NormedAddCommGroup V]  (p b : ℝ) (f : X → V) : ℝ≥0∞ := ∫⁻ h, ‖h‖ₑ ^ (-b) * modN μ p f h ∂μ
lemma measurable_modN {p:ℝ} {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {f : X → V} (hf : Measurable f) : Measurable (modN μ p f) := sorry
lemma lint_eq_eLpNorm  {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := sorry
end Core

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `g = (g_1, …, g_d)` is the weak gradient of `ψ : ℝ^d → ℂ`: all functions are locally
integrable and `∫ (∂_i φ) ψ = - ∫ φ g_i` for all real test functions `φ ∈ C_c^∞(ℝ^d)`. -/
def IsWeakGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) : Prop :=
  LocallyIntegrable ψ ∧ ∀ i, LocallyIntegrable (g i) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x
        = - ∫ x, ((φ x : ℝ) : ℂ) * g i x

/-- The Sobolev-Slobodeckij seminorm of order `σ ∈ (0,1)`, that is, the `L^p(ℝ^d × ℝ^d)` norm of
`|f x - f y| / |x - y| ^ (d/p + σ)`. For `p = ∞` this is the Hölder seminorm: then
`p.toReal = 0`, and `d / 0 = 0` in Lean. By convention it is `0` for `σ = 0`. -/
noncomputable def slobodeckij {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  if σ = 0 then 0 else
    eLpNorm (fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ))
      p (volume.prod volume)

/-- The norm of `W^{m+σ,p}(ℝ^d; ℂ)`, `m ∈ ℕ`, `σ ∈ [0,1)`, with value `∞` if the function is not
in the space: the `L^p` norms of all weak derivatives of order at most `m`, plus the seminorms of
order `σ` of those of order `m`. The weak gradient is unique a.e.; if there is none, the infimum
is `∞`. (`eLpNorm` is `∞` for functions that are not a.e. strongly measurable.) -/
noncomputable def sobolevNormAux {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) : ℕ → (E d → ℂ) → ℝ≥0∞
  | 0, f => eLpNorm f p volume + slobodeckij σ p f
  | m + 1, f => eLpNorm f p volume +
      ⨅ (g : Fin d → E d → ℂ) (_ : IsWeakGrad f g), ∑ i, sobolevNormAux σ p m (g i)

/-- The norm of `W^{s,p}(ℝ^d; ℂ)` for real `s ≥ 0`: Sobolev space for integer `s`,
Sobolev-Slobodeckij space for non-integer `s`; `W^{0,p} = L^p`. -/
noncomputable def sobolevNorm {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  sobolevNormAux (Int.fract s) p ⌊s⌋₊ f

/-- The `i`-th component of the phase-corrected gradient `conj ψ ∇ψ / |ψ|`, equal to `0` on
`{ψ = 0}`, where `g` is a weak gradient of `ψ`. -/
noncomputable def phaseGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) :
    E d → ℂ :=
  fun x => if ψ x = 0 then 0 else (starRingEnd ℂ) (ψ x) * g i x / (‖ψ x‖ : ℂ)

/-- The phase-corrected gradient `ψ ↦ conj ψ ∇ψ / |ψ|` maps `W^{s,p}(ℝ^d; ℂ)` into
`W^{s-1,p}(ℝ^d; ℂ^d)` and is continuous: if `ψ_n → ψ` in `W^{s,p}`, then the phase-corrected
gradients converge in `W^{s-1,p}` (componentwise). These spaces are normed, so continuity is the
same as sequential continuity. -/
def PhaseGradContinuous (d : ℕ) (s : ℝ) (p : ℝ≥0∞) : Prop :=
  (∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ), IsWeakGrad ψ g → sobolevNorm s p ψ < ∞ →
    ∀ i, sobolevNorm (s - 1) p (phaseGrad ψ g i) < ∞) ∧
  ∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (ψn : ℕ → E d → ℂ) (gn : ℕ → Fin d → E d → ℂ),
    IsWeakGrad ψ g → (∀ n, IsWeakGrad (ψn n) (gn n)) →
    sobolevNorm s p ψ < ∞ → (∀ n, sobolevNorm s p (ψn n) < ∞) →
    Tendsto (fun n => sobolevNorm s p (ψn n - ψ)) atTop (𝓝 0) →
    ∀ i, Tendsto (fun n => sobolevNorm (s - 1) p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i))
      atTop (𝓝 0)

/-- Answer to Problem 2 of arXiv:2610.35584 (Hientzsch, Scandone, Wegner), "Identify the optimal
range of parameters `d ∈ ℕ⁺`, `s ≥ 1`, and `p ∈ [1,∞]`, such that the nonlinear operator
`ψ ↦ ∇_∘ ψ` is continuous from `W^{s,p}(ℝ^d; ℂ)` into `W^{s-1,p}(ℝ^d; ℂ^d)`": for all `d ≥ 1`,
`s ≥ 1`, `p ∈ [1,∞]` it is continuous if and only if `p < ∞` and `s < 1 + 1/p`. -/
def Statement : Prop :=
  ∀ (d : ℕ) (s : ℝ) (p : ℝ≥0∞), 1 ≤ d → 1 ≤ s → 1 ≤ p →
    (PhaseGradContinuous d s p ↔ p ≠ ∞ ∧ s < 1 + 1 / p.toReal)

section bridge
variable {d : ℕ}

lemma slob_congr {σ : ℝ} {p : ℝ≥0∞} {f f' : E d → ℂ} (h : f =ᵐ[volume] f') :
    slobodeckij σ p f = slobodeckij σ p f' := by
  unfold slobodeckij
  split_ifs
  · rfl
  refine eLpNorm_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with z h1 h2
  rw [h1, h2]

lemma test_integrable {f : E d → ℂ} (hf : LocallyIntegrable f) {φ : E d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => ((φ x : ℝ) : ℂ) * f x) := by
  simpa [Complex.real_smul] using hf.integrable_smul_left_of_hasCompactSupport hφ hc

lemma dtest_cont {φ : E d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : E d) :
    Continuous fun x => fderiv ℝ φ x v := by
  have : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  fun_prop

lemma dtest_supp {φ : E d → ℝ} (hc : HasCompactSupport φ) (v : E d) :
    HasCompactSupport fun x => fderiv ℝ φ x v := hc.fderiv_apply ℝ v

lemma IsWeakGrad.sub {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ} (h : IsWeakGrad ψ g)
    (h' : IsWeakGrad ψ' g') : IsWeakGrad (ψ - ψ') (g - g') := by
  refine ⟨h.1.sub h'.1, fun i => ⟨(h.2 i).1.sub (h'.2 i).1, fun φ hφ hc => ?_⟩⟩
  have e1 := (h.2 i).2 φ hφ hc
  have e2 := (h'.2 i).2 φ hφ hc
  simp only [Pi.sub_apply, mul_sub]
  rw [integral_sub (test_integrable h.1 (dtest_cont hφ _) (dtest_supp hc _))
    (test_integrable h'.1 (dtest_cont hφ _) (dtest_supp hc _)),
    integral_sub (test_integrable (h.2 i).1 hφ.continuous hc)
    (test_integrable (h'.2 i).1 hφ.continuous hc), e1, e2]
  ring

lemma IsWeakGrad.congr {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ} (h : IsWeakGrad ψ g)
    (h1 : ψ =ᵐ[volume] ψ') (h2 : ∀ i, g i =ᵐ[volume] g' i) : IsWeakGrad ψ' g' := by
  refine ⟨h.1.congr h1, fun i => ⟨(h.2 i).1.congr (h2 i), fun φ hφ hc => ?_⟩⟩
  have e := (h.2 i).2 φ hφ hc
  rw [integral_congr_ae (g := fun x => ((φ x : ℝ) : ℂ) * g i x), ← e]
  · refine integral_congr_ae ?_
    filter_upwards [h1] with x hx; rw [hx]
  · filter_upwards [h2 i] with x hx; rw [hx]

lemma IsWeakGrad.unique {ψ : E d → ℂ} {g g' : Fin d → E d → ℂ} (h : IsWeakGrad ψ g)
    (h' : IsWeakGrad ψ g') (i : Fin d) : g i =ᵐ[volume] g' i := by
  refine ae_eq_of_integral_contDiff_smul_eq (h.2 i).1 (h'.2 i).1 fun φ hφ hc => ?_
  have e1 := (h.2 i).2 φ hφ hc
  have e2 := (h'.2 i).2 φ hφ hc
  simp only [Complex.real_smul]
  rw [e1] at e2
  exact neg_injective e2

lemma aux_one {σ : ℝ} {p : ℝ≥0∞} {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (h : IsWeakGrad ψ g) :
    sobolevNormAux σ p 1 ψ =
      eLpNorm ψ p volume + ∑ i, (eLpNorm (g i) p volume + slobodeckij σ p (g i)) := by
  simp only [sobolevNormAux]
  congr 1
  refine le_antisymm (iInf₂_le g h) (le_iInf₂ fun g' h' => ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.unique h' i
  rw [eLpNorm_congr_ae this, slob_congr this]

/-- The operator-valued gradient. -/
noncomputable def opG (g : Fin d → E d → ℂ) (x : E d) : E d →L[ℝ] ℂ :=
  ∑ i, ((EuclideanSpace.proj i : E d →L[ℝ] ℝ)).smulRight (g i x)

lemma opG_apply (g : Fin d → E d → ℂ) (x v : E d) :
    opG g x v = ∑ i, ((v i : ℝ) : ℂ) * g i x := by
  simp [opG, Complex.real_smul]

lemma opG_single (g : Fin d → E d → ℂ) (x : E d) (i : Fin d) :
    opG g x (EuclideanSpace.single i 1) = g i x := by
  rw [opG_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma opG_sub (g g' : Fin d → E d → ℂ) (x : E d) : opG g x - opG g' x = opG (g - g') x := by
  ext v
  simp only [ContinuousLinearMap.sub_apply, opG_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

lemma measurable_opG {g : Fin d → E d → ℂ} (hg : ∀ i, Measurable (g i)) : Measurable (opG g) := by
  have h : opG g = fun x => ∑ i, (ContinuousLinearMap.smulRightL ℝ (E d) ℂ
      (EuclideanSpace.proj i : E d →L[ℝ] ℝ)) (g i x) := by
    ext x v; simp [opG]
  rw [h]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).measurable.comp (hg i)

lemma enorm_opG_le (g : Fin d → E d → ℂ) (x : E d) : ‖opG g x‖ₑ ≤ ∑ i, ‖g i x‖ₑ := by
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [opG_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  gcongr
  exact EuclideanSpace.norm_apply_le v i

lemma enorm_opG_rpow_le {p : ℝ} (hp : 1 ≤ p) (g : Fin d → E d → ℂ) (x : E d) :
    ‖opG g x‖ₑ ^ p ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ i, ‖g i x‖ₑ ^ p := by
  refine (ENNReal.rpow_le_rpow (enorm_opG_le g x) (by linarith)).trans ?_
  simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => ‖g i x‖ₑ) hp

lemma apply_single_enorm_le (l : E d →L[ℝ] ℂ) (i : Fin d) :
    ‖l (EuclideanSpace.single i 1)‖ₑ ≤ ‖l‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using l.le_opNorm (EuclideanSpace.single i 1)

lemma IsWeakGrad.wg {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (h : IsWeakGrad ψ g) :
    WG volume ψ (opG g) := by
  refine ⟨h.1, ?_, fun φ hφ hc v => ?_⟩
  · have h1 : ∀ i, LocallyIntegrable (fun x =>
        ((EuclideanSpace.proj i : E d →L[ℝ] ℝ)).smulRight (g i x)) := fun i => by
      have := (h.2 i).1
      rw [locallyIntegrable_iff] at this ⊢
      intro K hK
      exact (ContinuousLinearMap.smulRightL ℝ (E d) ℂ
        (EuclideanSpace.proj i : E d →L[ℝ] ℝ)).integrable_comp (this K hK)
    exact locallyIntegrable_finset_sum _ fun i _ => h1 i
  · have hv : ∀ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * ψ x =
        ∑ i, ((v i : ℝ) : ℂ) * (((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x) := by
      intro x
      have : fderiv ℝ φ x v = ∑ i, v i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        conv_lhs => rw [show v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : E d) by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        simp [map_sum]
      rw [this]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hv2 : ∀ x, ((φ x : ℝ) : ℂ) * opG g x v =
        ∑ i, ((v i : ℝ) : ℂ) * (((φ x : ℝ) : ℂ) * g i x) := by
      intro x
      rw [opG_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hv, hv2]
    rw [integral_finset_sum _ fun i _ =>
        (test_integrable h.1 (dtest_cont hφ _) (dtest_supp hc _)).const_mul _,
      integral_finset_sum _ fun i _ =>
        (test_integrable (h.2 i).1 hφ.continuous hc).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, (h.2 i).2 φ hφ hc]; ring

lemma phaseGrad_eq (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) (x : E d) :
    phaseGrad ψ g i x = PG ψ (opG g) x (EuclideanSpace.single i 1) := by
  unfold phaseGrad PG
  rw [ContinuousLinearMap.smul_apply, opG_single]
  split_ifs with h
  · simp [h]
  · rw [smul_eq_mul]; ring

lemma slob_rpow {σ : ℝ} (hσ : 0 < σ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : E d → ℂ}
    (hf : Measurable f) :
    slobodeckij σ p f ^ p.toReal = tot volume p.toReal (d + σ * p.toReal) f := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  set q := p.toReal with hq
  have hq0 : 0 < q := by linarith
  have hm : Measurable fun z : E d × E d =>
      ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / q + σ) := by fun_prop
  have hm2 : Measurable fun z : E d × E d => ‖z.1‖ₑ ^ (-(d + σ * q)) *
      ‖f (z.2 + z.1) - f z.2‖ₑ ^ q := by fun_prop
  rw [slobodeckij, if_neg hσ.ne', eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by rintro rfl; simp at hp) hpt hm.aestronglyMeasurable, ← hq, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one,
    lintegral_prod_symm _ (hm.enorm.pow_const _).aemeasurable]
  calc _ = ∫⁻ y : E d, ∫⁻ h : E d, ‖h‖ₑ ^ (-(d + σ * q)) * ‖f (y + h) - f y‖ₑ ^ q := by
        congr 1; ext y
        rw [← lintegral_add_left_eq_self _ y]
        congr 1; ext h
        simp only [add_sub_cancel_left]
        by_cases hh : h = 0
        · simp [hh, hq0]
        · have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
          rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
            ofReal_norm, ← ENNReal.ofReal_rpow_of_pos hn, ofReal_norm,
            ENNReal.div_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ENNReal.rpow_neg,
            div_eq_mul_inv, mul_comm]
          congr 3
          field_simp
    _ = ∫⁻ h : E d, ∫⁻ y : E d, ‖h‖ₑ ^ (-(d + σ * q)) * ‖f (y + h) - f y‖ₑ ^ q :=
        lintegral_lintegral_swap (hm2.comp measurable_swap).aemeasurable
    _ = _ := by
        unfold tot modN
        congr 1; ext h
        rw [lintegral_const_mul]
        exact (by fun_prop : Measurable fun y => ‖f (y + h) - f y‖ₑ ^ q)

lemma lp_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {f : E d → ℂ} (hf : Measurable f) :
    eLpNorm f p volume ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  rw [lint_eq_eLpNorm volume hp1 hf.aestronglyMeasurable, ENNReal.ofReal_toReal hpt]

lemma lp_opG_le {p : ℝ} (hp : 1 ≤ p) {g : Fin d → E d → ℂ} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ‖opG g x‖ₑ ^ p ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ i, ∫⁻ x, ‖g i x‖ₑ ^ p := by
  rw [← lintegral_finset_sum _ fun i _ => by have := hg i; fun_prop,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
  exact lintegral_mono fun x => enorm_opG_rpow_le hp g x

lemma modN_opG_le {p : ℝ} (hp : 1 ≤ p) {g : Fin d → E d → ℂ} (hg : ∀ i, Measurable (g i))
    (h : E d) : modN volume p (opG g) h ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ i, modN volume p (g i) h := by
  have h1 := lp_opG_le hp (g := fun i x => g i (x + h) - g i x)
    (fun i => by have := hg i; fun_prop)
  refine le_trans (le_of_eq ?_) h1
  unfold modN
  congr 1; ext x; congr 2
  ext v
  simp only [ContinuousLinearMap.sub_apply, opG_apply, mul_sub, Finset.sum_sub_distrib]

lemma tot_opG_le {p b : ℝ} (hp : 1 ≤ p) {g : Fin d → E d → ℂ} (hg : ∀ i, Measurable (g i)) :
    tot volume p b (opG g) ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ i, tot volume p b (g i) := by
  unfold tot
  rw [← lintegral_finset_sum _ fun i _ => by
      have := measurable_modN (p := p) volume (hg i); fun_prop,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
  refine lintegral_mono fun h => ?_
  refine (mul_le_mul_right (modN_opG_le hp hg h) _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

end bridge
end Swarm
