import Mathlib
namespace Swarm
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set NormedSpace
open scoped ENNReal InnerProductSpace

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
end Swarm
