import Mathlib

/-!
# Radial nondegeneracy for Question 9.3 of arXiv:2610.41804: PARTIAL formalization

This file does NOT prove Question 9.3 (rate of the inverse iteration for the critical curl quotient).
It proves its key one-dimensional ingredient (Steps 1-3 of the write-up): the derivative `T` of the
double step at the radial minimiser has no eigenvalue `1` on the complement of the minimiser.

Dictionary: `r = (exp (2 t) - 1) / 2`, where `t` is the hyperbolic distance to the centre. Then
`sinh t dt = sig r dr`, `dt / sinh t ^ 2 = dr / r ^ 2`, and the radial energy is `∫ r |χ'|^(3/2) dr`.

Not formalized: Theorem 1.1 of the paper (sharp constant, existence, symmetry and uniqueness of the
profile, convergence without rate), the reduction of the curl problem to the hyperbolic plane, the
compactness of `T`, and Step 4 (from the spectral gap to the geometric rate).
-/

open MeasureTheory Set Filter Topology
namespace Swarm
/-- The weight `σ(r) = r (1 + 2 r)^(-3/2)`. -/
noncomputable def sig (r : ℝ) : ℝ := r * (1 + 2 * r) ^ (-(3 / 2) : ℝ)
/-- The primitive `r ↦ ∫_0^r g`. -/
noncomputable def cum (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, g s
/-- continuous, `O(1/(1+r))` -/
def Adm (f : ℝ → ℝ) : Prop := ContinuousOn f (Ioi 0) ∧ ∃ C, ∀ r, 0 < r → |f r| ≤ C / (1 + r)
/-- continuous, `O(1/(1+r)^2)` -/
def Dom (g : ℝ → ℝ) : Prop := ContinuousOn g (Ioi 0) ∧ ∃ C, ∀ r, 0 < r → |g r| ≤ C / (1 + r) ^ 2

lemma sig_pos {r : ℝ} (h : 0 < r) : 0 < sig r := by unfold sig; positivity
lemma sig_le {r : ℝ} (h : 0 < r) : sig r ≤ 1 := by
  unfold sig
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
  calc r ≤ (1 + 2 * r) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
lemma sig_deriv {r : ℝ} (h : 0 < r) :
    HasDerivAt sig ((1 + 2 * r) ^ (-(3 / 2) : ℝ) * (1 - 3 * r / (1 + 2 * r))) r := by
  have h0 : (0:ℝ) < 1 + 2 * r := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).const_add 1
  have h2 := h1.rpow_const (p := (-(3/2) : ℝ)) (Or.inl h0.ne')
  have h3 := (hasDerivAt_id r).mul h2
  refine h3.congr_deriv ?_
  rw [show (-(3/2) - 1 : ℝ) = -(3/2) + (-1) by ring, Real.rpow_add h0, Real.rpow_neg_one]
  simp only [id]; field_simp; ring
lemma sig_cont : ContinuousOn sig (Ioi 0) := fun _ h => (sig_deriv h).continuousAt.continuousWithinAt

lemma base_deriv {r : ℝ} (h : 0 ≤ r) :
    HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + r) ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add 1
  refine ((hasDerivAt_id r).div h1 (by positivity)).congr_deriv ?_
  simp

lemma base_tendsto : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
  have : Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_id))
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp; ring

lemma base_int : IntegrableOn (fun r : ℝ => 1 / (1 + r) ^ 2) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (base_deriv le_rfl).continuousAt.continuousWithinAt
    (fun x hx => base_deriv (le_of_lt hx)) (fun x _ => by positivity) base_tendsto

lemma Dom.integrable {g : ℝ → ℝ} (h : Dom g) : IntegrableOn g (Ioi 0) := by
  obtain ⟨hc, C, hC⟩ := h
  refine (base_int.const_mul C).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
  rw [Real.norm_eq_abs, mul_one_div]; exact hC r hr

lemma Dom.ii {g : ℝ → ℝ} (h : Dom g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact h.integrable.mono_set fun x hx => lt_of_le_of_lt (le_min ha hb) hx.1

lemma cum_bound {g : ℝ → ℝ} {C : ℝ} (hC : ∀ r, 0 < r → |g r| ≤ C / (1 + r) ^ 2)
    {r : ℝ} (hr : 0 < r) : |cum g r| ≤ C * (r / (1 + r)) := by
  have hbi : IntervalIntegrable (fun s : ℝ => C * (1 / (1 + s) ^ 2)) volume 0 r := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff, uIoc_of_le hr.le]
    exact base_int.mono_set fun x hx => hx.1
  have h2 : ∫ s in (0:ℝ)..r, C * (1 / (1 + s) ^ 2) = C * (r / (1 + r)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x / (1 + x))]
    · simp
    · intro x hx
      rw [uIcc_of_le hr.le] at hx
      exact base_deriv hx.1
    · rw [intervalIntegrable_iff, uIoc_of_le hr.le]
      exact base_int.mono_set fun x hx => hx.1
  rw [← h2]
  unfold cum
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hr.le ?_ hbi
  refine Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs, mul_one_div]; exact hC x hx.1

lemma cum_deriv {g : ℝ → ℝ} (h : Dom g) {r : ℝ} (hr : 0 < r) : HasDerivAt (cum g) (g r) r := by
  refine intervalIntegral.integral_hasDerivAt_right (h.ii le_rfl hr.le) ?_
    (h.1.continuousAt (Ioi_mem_nhds hr))
  exact h.1.stronglyMeasurableAtFilter isOpen_Ioi r hr

lemma cum_zero {g : ℝ → ℝ} (h : Dom g) : Tendsto (cum g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, C, hC⟩ := h
  have h1 : Tendsto (fun r : ℝ => C * (r / (1 + r))) (𝓝[>] 0) (𝓝 0) := by
    have := ((base_deriv le_rfl).continuousAt.tendsto.const_mul C)
    simp only [zero_div, add_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact cum_bound hC hr

lemma cum_bdd {g : ℝ → ℝ} (h : Dom g) : ∃ B, 0 ≤ B ∧ ∀ r, 0 < r → |cum g r| ≤ B * (r / (1 + r)) := by
  obtain ⟨_, C, hC⟩ := h
  have : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    norm_num at h1; linarith
  exact ⟨C, this, fun r hr => cum_bound hC hr⟩

lemma Adm.C0 {f : ℝ → ℝ} (h : Adm f) : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → |f r| ≤ C / (1 + r) := by
  obtain ⟨_, C, hC⟩ := h
  have : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    norm_num at h1; linarith
  exact ⟨C, this, hC⟩

lemma Adm.dom2 {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) : Dom (fun r => f r * g r * sig r) := by
  obtain ⟨C, hC0, hC⟩ := hf.C0
  obtain ⟨D, hD0, hD⟩ := hg.C0
  refine ⟨(hf.1.mul hg.1).mul sig_cont, C * D, fun r hr => ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (sig_pos hr)]
  calc |f r| * |g r| * sig r ≤ (C / (1 + r)) * (D / (1 + r)) * 1 :=
        mul_le_mul (mul_le_mul (hC r hr) (hD r hr) (abs_nonneg _) (by positivity)) (sig_le hr)
          (sig_pos hr).le (by positivity)
    _ = _ := by field_simp

lemma Dom.mulAdm {f g : ℝ → ℝ} (hf : Dom f) (hg : Adm g) : Dom (fun r => f r * g r) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD0, hD⟩ := hg.C0
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    norm_num at h1; linarith
  refine ⟨hf.1.mul hg.1, C * D, fun r hr => ?_⟩
  rw [abs_mul]
  calc |f r| * |g r| ≤ (C / (1 + r)^2) * (D / (1 + r)) :=
        mul_le_mul (hC r hr) (hD r hr) (abs_nonneg _) (by positivity)
    _ ≤ (C / (1 + r)^2) * D := by
        refine mul_le_mul_of_nonneg_left (div_le_self hD0 (by linarith)) (by positivity)
    _ = _ := by ring

/-- `A B C / r^2` for primitives is dominated -/
lemma dom_ccc {a b c : ℝ → ℝ} (ha : Dom a) (hb : Dom b) (hc : Dom c) :
    Dom (fun r => cum a r * cum b r * cum c r / r ^ 2) := by
  obtain ⟨A, hA0, hA⟩ := cum_bdd ha
  obtain ⟨B, hB0, hB⟩ := cum_bdd hb
  obtain ⟨C, hC0, hC⟩ := cum_bdd hc
  have ca : ∀ {g}, Dom g → ContinuousOn (cum g) (Ioi 0) :=
    fun h r hr => (cum_deriv h hr).continuousAt.continuousWithinAt
  refine ⟨(((ca ha).mul (ca hb)).mul (ca hc)).div (by fun_prop) (fun r hr => (pow_pos hr 2).ne'),
    A * B * C, fun r hr => ?_⟩
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr 2)]
  have h1 : |cum a r| * |cum b r| * |cum c r| ≤
      (A * (r / (1 + r))) * (B * (r / (1 + r))) * (C * (r / (1 + r))) := by
    have := hA r hr; have := hB r hr; have := hC r hr
    gcongr
  calc _ ≤ (A * (r / (1 + r))) * (B * (r / (1 + r))) * (C * (r / (1 + r))) / r ^ 2 := by gcongr
    _ = (A * B * C / (1 + r) ^ 2) * (r / (1 + r)) := by field_simp
    _ ≤ (A * B * C / (1 + r) ^ 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]; linarith
    _ = _ := mul_one _

lemma Adm.tendsto {f : ℝ → ℝ} (h : Adm f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := h.C0
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_atTop_add_const_left _ 1 tendsto_id))
  filter_upwards [eventually_gt_atTop 0] with r hr using hC r hr

/-- integration by parts for `f * cum g` -/
lemma ibp {f f' g : ℝ → ℝ} (hf : Adm f) (hg : Dom g) (hd : ∀ r, 0 < r → HasDerivAt f (f' r) r)
    (hi : IntegrableOn (fun r => f' r * cum g r) (Ioi 0)) :
    ∫ r in Ioi 0, f r * g r = - ∫ r in Ioi 0, f' r * cum g r := by
  have hfg : IntegrableOn (fun r => f r * g r) (Ioi 0) := by
    have := (hg.mulAdm hf).integrable
    simpa only [mul_comm] using this
  obtain ⟨C, hC0, hC⟩ := hf.C0
  obtain ⟨B, hB0, hB⟩ := cum_bdd hg
  have hbd : ∀ r, 0 < r → |f r| ≤ C := fun r hr => (hC r hr).trans (div_le_self hC0 (by linarith))
  have t0 : Tendsto (fun r => f r * cum g r) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => C * |cum g r|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd r hr) (abs_nonneg _)
    · simpa using (cum_zero hg).abs.const_mul C
  have t1 : Tendsto (fun r => f r * cum g r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => |f r| * B) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((hB r hr).trans ?_) (abs_nonneg _)
      refine mul_le_of_le_one_right hB0 ?_
      rw [div_le_one (by positivity)]; linarith
    · simpa using hf.tendsto.abs.mul_const B
  have hz : (fun r => f r * cum g r) 0 = 0 := by simp [cum]
  have hc : ContinuousWithinAt (fun r => f r * cum g r) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    rw [hz]; exact t0
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r => f r * cum g r) hc
    (fun r hr => (hd r hr).mul (cum_deriv hg hr)) (hi.add hfg) t1
  replace this := this.trans (congrArg (fun t : ℝ => 0 - t) hz)
  have h2 := integral_add hi hfg
  exact eq_neg_of_add_eq_zero_right (h2.symm.trans (this.trans (sub_zero 0)))

/-! ### Step 1: second-order consequence of minimality -/

/-- `m(f) = ∫ |f|^3 σ` -/
noncomputable def mass (f : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), |f r| ^ 3 * sig r
/-- `J_f(r) = ∫_0^r f^2 σ` -/
noncomputable def flux (f : ℝ → ℝ) : ℝ → ℝ := cum (fun s => f s * f s * sig s)
/-- `E(f) = ∫ J_f^3 / r^2` -/
noncomputable def energy (f : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), flux f r ^ 3 / r ^ 2

/-- positive radial solution of the profile equation `ψ' = - J_ψ^2 / r^2` -/
structure IsProfile (ψ : ℝ → ℝ) : Prop where
  adm : Adm ψ
  pos : ∀ r, 0 < r → 0 < ψ r
  ode : ∀ r, 0 < r → HasDerivAt ψ (-(flux ψ r ^ 2 / r ^ 2)) r

lemma cube_bound (a b : ℝ) (ha : 0 ≤ a) :
    |a + b| ^ 3 ≤ a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + 8 * |b| ^ 3 := by
  rcases le_total 0 (a + b) with h | h
  · rw [abs_of_nonneg h]
    have h1 : b ^ 3 ≤ |b| ^ 3 := by
      rw [← abs_pow]; exact le_abs_self _
    have h2 : 0 ≤ |b| ^ 3 := by positivity
    nlinarith
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith : b ≤ 0)]
    obtain ⟨c, rfl⟩ : ∃ c, b = -c := ⟨-b, by ring⟩
    have hc : a ≤ c := by linarith
    have : 0 ≤ a * c * (c - a) := mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
    have h3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have h4 : 0 ≤ a ^ 3 := by positivity
    nlinarith

lemma Adm.abs' {f : ℝ → ℝ} (h : Adm f) : Adm (fun r => |f r|) := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨h.1.abs, C, fun r hr => by rw [abs_abs]; exact hC r hr⟩

lemma Adm.add_smul {f g : ℝ → ℝ} (hf : Adm f) (hg : Adm g) (c : ℝ) :
    Adm (fun r => f r + c * g r) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.add (hg.1.const_smul c), C + |c| * D, fun r hr => ?_⟩
  calc |f r + c * g r| ≤ |f r| + |c| * |g r| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C / (1 + r) + |c| * (D / (1 + r)) := by
        have := hC r hr; have := hD r hr
        gcongr
    _ = _ := by ring

lemma cum_flux_expand {ψ h : ℝ → ℝ} (hψ : Adm ψ) (hh : Adm h) (e : ℝ) {r : ℝ} (hr : 0 < r) :
    flux (fun s => ψ s + e * h s) r =
      flux ψ r + 2 * e * cum (fun s => ψ s * h s * sig s) r + e ^ 2 * flux h r := by
  unfold flux cum
  have i1 := (hψ.dom2 hψ).ii le_rfl hr.le
  have i2 := (hψ.dom2 hh).ii le_rfl hr.le
  have i3 := (hh.dom2 hh).ii le_rfl hr.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 (i2.const_mul _),
    ← intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

lemma ibp_profile {ψ g : ℝ → ℝ} (hψ : IsProfile ψ) (hg : Dom g) :
    ∫ r in Ioi 0, ψ r * g r = ∫ r in Ioi 0, flux ψ r * flux ψ r * cum g r / r ^ 2 := by
  have d := hψ.adm.dom2 hψ.adm
  have hi := (dom_ccc d d hg).integrable
  rw [ibp hψ.adm hg hψ.ode, ← integral_neg]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    ring
  · refine hi.neg.congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.neg_apply, flux]; ring

lemma second_order {ψ h : ℝ → ℝ} (hψ : IsProfile ψ)
    (hmax : ∀ f, Adm f → energy f * mass ψ ≤ mass f ^ 2) (hh : Adm h)
    (orth : ∫ r in Ioi 0, ψ r * (ψ r * h r * sig r) = 0) :
    4 * ∫ r in Ioi 0, flux ψ r * cum (fun s => ψ s * h s * sig s) r *
        cum (fun s => ψ s * h s * sig s) r / r ^ 2 ≤
      ∫ r in Ioi 0, ψ r * (h r * h r * sig r) := by
  have dJ := hψ.adm.dom2 hψ.adm
  have dj := hψ.adm.dom2 hh
  have dk := hh.dom2 hh
  set j := cum (fun s => ψ s * h s * sig s) with hj
  set A := ∫ r in Ioi 0, ψ r * (h r * h r * sig r) with hA
  set S := ∫ r in Ioi 0, flux ψ r * j r * j r / r ^ 2 with hS
  have hI : mass ψ = ∫ r in Ioi 0, ψ r * (ψ r * ψ r * sig r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [abs_of_pos (hψ.pos r hr)]; ring
  have mI : IntegrableOn (fun r => ψ r * (ψ r * ψ r * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using (dJ.mulAdm hψ.adm).integrable
  have mj : IntegrableOn (fun r => ψ r * (ψ r * h r * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using (dj.mulAdm hψ.adm).integrable
  have mA : IntegrableOn (fun r => ψ r * (h r * h r * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using (dk.mulAdm hψ.adm).integrable
  have mH : IntegrableOn (fun r => |h r| * (|h r| * |h r| * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using ((hh.abs'.dom2 hh.abs').mulAdm hh.abs').integrable
  have hIpos : 0 < mass ψ := by
    rw [hI, setIntegral_pos_iff_support_of_nonneg_ae _ mI]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0:ℝ)) fun r hr => ⟨?_, hr⟩)
      · simp
      · have := hψ.pos r hr; have := sig_pos hr
        exact (by positivity : ψ r * (ψ r * ψ r * sig r) ≠ 0)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr => ?_
      have := hψ.pos r hr; have := sig_pos hr
      simp only [Pi.zero_apply]; positivity
  set H := ∫ r in Ioi 0, |h r| * (|h r| * |h r| * sig r) with hH
  -- integrals in the energy
  have e0 := ibp_profile hψ dJ
  have e1 := ibp_profile hψ dj
  have e2 := ibp_profile hψ dk
  rw [orth] at e1
  rw [← hI] at e0
  rw [← hA] at e2
  have i0 := (dom_ccc dJ dJ dJ).integrable
  have i1 := (dom_ccc dJ dJ dj).integrable
  have i2 := (dom_ccc dJ dJ dk).integrable
  have i3 := (dom_ccc dJ dj dj).integrable
  have i4 := (dom_ccc dJ dj dk).integrable
  have i5 := (dom_ccc dj dj dj).integrable
  have i6 := (dom_ccc dJ dk dk).integrable
  have i7 := (dom_ccc dj dj dk).integrable
  have i8 := (dom_ccc dj dk dk).integrable
  have i9 := (dom_ccc dk dk dk).integrable
  obtain ⟨R3, R4, R5, R6, hE⟩ : ∃ R3 R4 R5 R6 : ℝ, ∀ e : ℝ,
      energy (fun s => ψ s + e * h s) = mass ψ + e ^ 2 * (3 * A + 12 * S) +
        e ^ 3 * R3 + e ^ 4 * R4 + e ^ 5 * R5 + e ^ 6 * R6 := by
    refine ⟨12 * (∫ r in Ioi 0, flux ψ r * j r * flux h r / r ^ 2) +
        8 * ∫ r in Ioi 0, j r * j r * j r / r ^ 2,
      3 * (∫ r in Ioi 0, flux ψ r * flux h r * flux h r / r ^ 2) +
        12 * ∫ r in Ioi 0, j r * j r * flux h r / r ^ 2,
      6 * ∫ r in Ioi 0, j r * flux h r * flux h r / r ^ 2,
      ∫ r in Ioi 0, flux h r * flux h r * flux h r / r ^ 2, fun e => ?_⟩
    have key : energy (fun s => ψ s + e * h s) = ∫ r in Ioi 0,
        (flux ψ r * flux ψ r * flux ψ r / r ^ 2 + (6 * e) * (flux ψ r * flux ψ r * j r / r ^ 2)
        + (3 * e ^ 2) * (flux ψ r * flux ψ r * flux h r / r ^ 2)
        + (12 * e ^ 2) * (flux ψ r * j r * j r / r ^ 2)
        + (12 * e ^ 3) * (flux ψ r * j r * flux h r / r ^ 2)
        + (8 * e ^ 3) * (j r * j r * j r / r ^ 2)
        + (3 * e ^ 4) * (flux ψ r * flux h r * flux h r / r ^ 2)
        + (12 * e ^ 4) * (j r * j r * flux h r / r ^ 2)
        + (6 * e ^ 5) * (j r * flux h r * flux h r / r ^ 2)
        + (e ^ 6) * (flux h r * flux h r * flux h r / r ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [cum_flux_expand hψ.adm hh e hr]
      ring
    have q1 := i0.add (i1.const_mul (6 * e))
    have q2 := q1.add (i2.const_mul (3 * e ^ 2))
    have q3 := q2.add (i3.const_mul (12 * e ^ 2))
    have q4 := q3.add (i4.const_mul (12 * e ^ 3))
    have q5 := q4.add (i5.const_mul (8 * e ^ 3))
    have q6 := q5.add (i6.const_mul (3 * e ^ 4))
    have q7 := q6.add (i7.const_mul (12 * e ^ 4))
    have q8 := q7.add (i8.const_mul (6 * e ^ 5))
    rw [key]
    erw [integral_add q8 (i9.const_mul _), integral_add q7 (i8.const_mul _),
      integral_add q6 (i7.const_mul _), integral_add q5 (i6.const_mul _),
      integral_add q4 (i5.const_mul _), integral_add q3 (i4.const_mul _),
      integral_add q2 (i3.const_mul _), integral_add q1 (i2.const_mul _),
      integral_add i0 (i1.const_mul _)]
    simp only [integral_const_mul]
    unfold flux at e0 e1 e2 hS ⊢
    rw [← e0, ← e1, ← e2, ← hS]
    ring
  have hM : ∀ e : ℝ, 0 < e → mass (fun s => ψ s + e * h s) ≤
      mass ψ + e ^ 2 * (3 * A) + e ^ 3 * (8 * H) := by
    intro e he
    have key : (∫ r in Ioi 0, (ψ r * (ψ r * ψ r * sig r) + (3 * e) * (ψ r * (ψ r * h r * sig r))
        + (3 * e ^ 2) * (ψ r * (h r * h r * sig r))
        + (8 * e ^ 3) * (|h r| * (|h r| * |h r| * sig r)))) =
        mass ψ + e ^ 2 * (3 * A) + e ^ 3 * (8 * H) := by
      have q1 := mI.add (mj.const_mul (3 * e))
      have q2 := q1.add (mA.const_mul (3 * e ^ 2))
      erw [integral_add q2 (mH.const_mul _), integral_add q1 (mA.const_mul _),
        integral_add mI (mj.const_mul _)]
      simp only [integral_const_mul]
      rw [orth, ← hI, ← hA, ← hH]; ring
    rw [← key]
    have dF := hψ.adm.add_smul hh e
    refine setIntegral_mono_on ?_ (((mI.add (mj.const_mul (3 * e))).add
      (mA.const_mul (3 * e ^ 2))).add (mH.const_mul (8 * e ^ 3))) measurableSet_Ioi ?_
    · refine ((dF.abs'.dom2 dF.abs').mulAdm dF.abs').integrable.congr
        (Eventually.of_forall fun r => ?_)
      ring
    · intro r hr
      have := cube_bound (ψ r) (e * h r) (hψ.pos r hr).le
      have := mul_le_mul_of_nonneg_right this (sig_pos hr).le
      refine this.trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos he]; ring
  -- compare
  have hG : ∀ e : ℝ, 0 < e → 0 ≤ mass ψ * (3 * A - 12 * S) + e * (16 * mass ψ * H - R3 * mass ψ)
      + e ^ 2 * (9 * A ^ 2 - R4 * mass ψ) + e ^ 3 * (48 * A * H - R5 * mass ψ)
      + e ^ 4 * (64 * H ^ 2 - R6 * mass ψ) := by
    intro e he
    have h1 := hmax _ (hψ.adm.add_smul hh e)
    have h0 : 0 ≤ mass (fun s => ψ s + e * h s) :=
      setIntegral_nonneg measurableSet_Ioi fun r hr => by have := sig_pos hr; positivity
    have h2 := pow_le_pow_left₀ h0 (hM e he) 2
    rw [hE] at h1
    have h3 := h1.trans h2
    have h4 : 0 ≤ e ^ 2 * (mass ψ * (3 * A - 12 * S) + e * (16 * mass ψ * H - R3 * mass ψ)
      + e ^ 2 * (9 * A ^ 2 - R4 * mass ψ) + e ^ 3 * (48 * A * H - R5 * mass ψ)
      + e ^ 4 * (64 * H ^ 2 - R6 * mass ψ)) := by nlinarith
    exact nonneg_of_mul_nonneg_right h4 (by positivity)
  have hlim : Tendsto (fun e : ℝ => mass ψ * (3 * A - 12 * S) + e * (16 * mass ψ * H - R3 * mass ψ)
      + e ^ 2 * (9 * A ^ 2 - R4 * mass ψ) + e ^ 3 * (48 * A * H - R5 * mass ψ)
      + e ^ 4 * (64 * H ^ 2 - R6 * mass ψ)) (𝓝[>] 0) (𝓝 (mass ψ * (3 * A - 12 * S))) := by
    have hc : Continuous (fun e : ℝ => mass ψ * (3 * A - 12 * S)
      + e * (16 * mass ψ * H - R3 * mass ψ)
      + e ^ 2 * (9 * A ^ 2 - R4 * mass ψ) + e ^ 3 * (48 * A * H - R5 * mass ψ)
      + e ^ 4 * (64 * H ^ 2 - R6 * mass ψ)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h5 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with e he using hG e he)
  have h6 := nonneg_of_mul_nonneg_right h5 hIpos
  linarith

/-! ### Step 3: the comparison function -/

lemma ratio_lt {a b : ℝ} (ha : 0 < a) (h : a < b) : a / (1 + 2 * a) < b / (1 + 2 * b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma tendsto_r_sq0 : Tendsto (fun r : ℝ => r / (1 + r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun r : ℝ => r / (1 + r) ^ 2) 0 :=
    ContinuousAt.div continuousAt_id
      ((continuous_const.add continuous_id).pow 2).continuousAt (by change ((1:ℝ) + 0) ^ 2 ≠ 0; norm_num)
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this
lemma tendsto_r_sq1 : Tendsto (fun r : ℝ => r / (1 + r) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun r : ℝ => 1 / (1 + r)) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id))
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma flux_pos {ψ : ℝ → ℝ} (hψ : IsProfile ψ) {r : ℝ} (hr : 0 < r) : 0 < flux ψ r := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hψ.adm.dom2 hψ.adm).ii le_rfl hr.le) (fun x hx => ?_) hr
  have := hψ.pos x hx.1; have := sig_pos hx.1
  positivity

lemma step3 {ψ x : ℝ → ℝ} (hψ : IsProfile ψ) (hx : Adm x)
    (hxd : ∀ r, 0 < r → HasDerivAt x
      (-(4 * flux ψ r / r ^ 2 * cum (fun s => ψ s * x s * sig s) r)) r)
    {r₀ : ℝ} (h0 : 0 < r₀) (hl : ∀ r, 0 < r → r < r₀ → 0 ≤ x r) (hu : ∀ r, r₀ < r → x r ≤ 0)
    {r₁ : ℝ} (h1 : 0 < r₁) (h10 : r₁ ≠ r₀) (hne : x r₁ ≠ 0) : False := by
  set j := cum (fun s => ψ s * x s * sig s) with hj
  set J := flux ψ with hJ
  have dj := hψ.adm.dom2 hx
  have dJ := hψ.adm.dom2 hψ.adm
  set c : ℝ := 1 - 2 * r₀ / (1 + 2 * r₀) with hc
  set W : ℝ → ℝ := fun r => -(J r ^ 2 / r) + c * ψ r with hW
  set P : ℝ → ℝ := fun r => (c - 1) / 2 * J r + r * sig r * ψ r ^ 2 with hP
  set B : ℝ → ℝ := fun r => x r * P r - 2 * W r * j r with hB
  have hBd : ∀ r, 0 < r → HasDerivAt B
      (x r * (3 * sig r * ψ r ^ 2 * (r₀ / (1 + 2 * r₀) - r / (1 + 2 * r)))) r := by
    intro r hr
    have hJd : HasDerivAt J (ψ r * ψ r * sig r) r := cum_deriv dJ hr
    have hjd : HasDerivAt j (ψ r * x r * sig r) r := cum_deriv dj hr
    have hψd := hψ.ode r hr
    have hWd := (((hJd.pow 2).div (hasDerivAt_id r) hr.ne').neg).add (hψd.const_mul c)
    have hPd := (hJd.const_mul ((c - 1) / 2)).add
      (((hasDerivAt_id r).mul (sig_deriv hr)).mul (hψd.pow 2))
    have hBd := ((hxd r hr).mul hPd).sub ((hWd.const_mul 2).mul hjd)
    refine (hBd.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [hB, hP, hW]
    · have e1 : (1:ℝ) + 2 * r ≠ 0 := by positivity
      have e2 : (1:ℝ) + 2 * r₀ ≠ 0 := by positivity
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.div_apply, id, ← hJ]
      have hs : sig r = r * (1 + 2 * r) ^ (-(3 / 2) : ℝ) := rfl
      rw [hs, hc]
      generalize (1 + 2 * r) ^ (-(3 / 2) : ℝ) = K
      field_simp
      ring
  -- bounds
  obtain ⟨C, hC0, hC⟩ := hψ.adm.C0
  obtain ⟨X, hX0, hX⟩ := hx.C0
  obtain ⟨BJ, hBJ0, hBJ⟩ := cum_bdd dJ
  obtain ⟨Bj, hBj0, hBj⟩ := cum_bdd dj
  have frac : ∀ r : ℝ, 0 < r → r / (1 + r) ≤ 1 := fun r hr => by
    rw [div_le_one (by positivity)]; linarith
  have frac2 : ∀ r : ℝ, 0 < r → r / (1 + r) ^ 2 ≤ 1 := fun r hr => by
    rw [div_le_one (by positivity)]; nlinarith
  have bJ : ∀ r, 0 < r → |J r| ≤ BJ := fun r hr =>
    (hBJ r hr).trans (mul_le_of_le_one_right hBJ0 (frac r hr))
  have bj : ∀ r, 0 < r → |j r| ≤ Bj := fun r hr =>
    (hBj r hr).trans (mul_le_of_le_one_right hBj0 (frac r hr))
  have bx : ∀ r, 0 < r → |x r| ≤ X := fun r hr =>
    (hX r hr).trans (div_le_self hX0 (by linarith))
  have bψ : ∀ r, 0 < r → |ψ r| ≤ C := fun r hr =>
    (hC r hr).trans (div_le_self hC0 (by linarith))
  have q1 : ∀ r, 0 < r → |J r ^ 2 / r| ≤ BJ ^ 2 * (r / (1 + r) ^ 2) := by
    intro r hr
    rw [abs_div, abs_pow, abs_of_pos hr]
    have := pow_le_pow_left₀ (abs_nonneg _) (hBJ r hr) 2
    calc |J r| ^ 2 / r ≤ (BJ * (r / (1 + r))) ^ 2 / r := by gcongr; exact hBJ r hr
      _ = _ := by field_simp
  have q2 : ∀ r, 0 < r → |r * sig r * ψ r ^ 2| ≤ C ^ 2 * (r / (1 + r) ^ 2) := by
    intro r hr
    have := sig_pos hr
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_of_pos this]
    calc r * sig r * |ψ r| ^ 2 ≤ r * 1 * (C / (1 + r)) ^ 2 := by
          gcongr
          · exact sig_le hr
          · exact hC r hr
      _ = _ := by field_simp
  have bP : ∀ r, 0 < r → |P r| ≤ |(c - 1) / 2| * BJ + C ^ 2 := by
    intro r hr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bJ r hr) (abs_nonneg _)
    · exact (q2 r hr).trans (mul_le_of_le_one_right (by positivity) (frac2 r hr))
  have bW : ∀ r, 0 < r → |W r| ≤ BJ ^ 2 + |c| * C := by
    intro r hr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      exact (q1 r hr).trans (mul_le_of_le_one_right (by positivity) (frac2 r hr))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bψ r hr) (abs_nonneg _)
  have ev0 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have ev1 : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have P0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have a1 := (cum_zero dJ).const_mul ((c - 1) / 2)
    have a2 : Tendsto (fun r => r * sig r * ψ r ^ 2) (𝓝[>] 0) (𝓝 0) :=
      squeeze_zero_norm' (ev0.mono q2) (by simpa using tendsto_r_sq0.const_mul (C ^ 2))
    have a3 := a1.add a2
    rw [mul_zero, add_zero] at a3
    exact a3
  have W1 : Tendsto W atTop (𝓝 0) := by
    have a2 : Tendsto (fun r => J r ^ 2 / r) atTop (𝓝 0) :=
      squeeze_zero_norm' (ev1.mono q1) (by simpa using tendsto_r_sq1.const_mul (BJ ^ 2))
    simpa using a2.neg.add (hψ.adm.tendsto.const_mul c)
  have T0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun r => x r * P r) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => X * |P r|) (ev0.mono fun r hr => ?_)
        (by simpa using P0.abs.const_mul X)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (bx r hr) (abs_nonneg _)
    have a2 : Tendsto (fun r => W r * j r) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => (BJ ^ 2 + |c| * C) * |j r|)
        (ev0.mono fun r hr => ?_) (by simpa using (cum_zero dj).abs.const_mul (BJ ^ 2 + |c| * C))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (bW r hr) (abs_nonneg _)
    have := a1.sub (a2.const_mul 2)
    simpa [hB, mul_assoc] using this
  have T1 : Tendsto B atTop (𝓝 0) := by
    have a1 : Tendsto (fun r => x r * P r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => |x r| * (|(c - 1) / 2| * BJ + C ^ 2))
        (ev1.mono fun r hr => ?_) (by simpa using hx.tendsto.abs.mul_const (|(c - 1) / 2| * BJ + C ^ 2))
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (bP r hr) (abs_nonneg _)
    have a2 : Tendsto (fun r => W r * j r) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => |W r| * Bj)
        (ev1.mono fun r hr => ?_) (by simpa using W1.abs.mul_const Bj)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (bj r hr) (abs_nonneg _)
    have := a1.sub (a2.const_mul 2)
    simpa [hB, mul_assoc] using this
  -- monotone
  have sgn : ∀ r, 0 < r →
      0 ≤ x r * (3 * sig r * ψ r ^ 2 * (r₀ / (1 + 2 * r₀) - r / (1 + 2 * r))) := by
    intro r hr
    have := sig_pos hr
    rcases lt_trichotomy r r₀ with h | h | h
    · exact mul_nonneg (hl r hr h) (mul_nonneg (by positivity) (by linarith [ratio_lt hr h]))
    · subst h; simp
    · exact mul_nonneg_of_nonpos_of_nonpos (hu r h)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [ratio_lt h0 h]))
  have mono : MonotoneOn B (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr => (hBd r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun r hr => (hBd r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro r hr; rw [(hBd r hr).deriv]; exact sgn r hr
  have zero : ∀ r, 0 < r → B r = 0 := by
    intro r hr
    refine le_antisymm ?_ ?_
    · exact ge_of_tendsto T1 (by
        filter_upwards [eventually_ge_atTop r] with y hy
        exact mono hr (lt_of_lt_of_le hr hy) hy)
    · exact le_of_tendsto T0 (by
        filter_upwards [Ioo_mem_nhdsGT hr] with y hy
        exact mono hy.1 hr hy.2.le)
  have d1 : HasDerivAt B 0 r₁ :=
    (hasDerivAt_const r₁ (0:ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds h1] with y hy using zero y hy)
  have := (hBd r₁ h1).unique d1
  have s1 := sig_pos h1
  have p1 := hψ.pos r₁ h1
  have hd : r₀ / (1 + 2 * r₀) - r₁ / (1 + 2 * r₁) ≠ 0 := by
    rcases lt_or_gt_of_ne h10 with h | h
    · exact (sub_pos.2 (ratio_lt h1 h)).ne'
    · exact (sub_neg.2 (ratio_lt h0 h)).ne
  exact (mul_ne_zero hne (mul_ne_zero (by positivity) hd)) this

/-! ### Step 2: the eigenfunction has at most one zero -/

lemma unique_zero {p q x y : ℝ → ℝ} (hp : ContinuousOn p (Ioi 0)) (hq : ContinuousOn q (Ioi 0))
    (hx : ∀ r, 0 < r → HasDerivAt x (p r * y r) r) (hy : ∀ r, 0 < r → HasDerivAt y (q r * x r) r)
    {c : ℝ} (hc : 0 < c) (xc : x c = 0) (yc : y c = 0) : ∀ r, 0 < r → x r = 0 := by
  intro r hr
  have hsub : uIcc c r ⊆ Ioi 0 := fun s hs => lt_of_lt_of_le (lt_min hc hr) hs.1
  obtain ⟨M1, hM1⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hp.mono hsub)
  obtain ⟨M2, hM2⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hq.mono hsub)
  set L := M1 + M2
  set N : ℝ → ℝ := fun s => x s ^ 2 + y s ^ 2 with hN
  have hNd : ∀ s, 0 < s → HasDerivAt N (2 * (p s + q s) * (x s * y s)) s := fun s hs => by
    refine (((hx s hs).pow 2).add ((hy s hs).pow 2)).congr_deriv ?_
    push_cast; ring
  have hNb : ∀ s ∈ uIcc c r, |2 * (p s + q s) * (x s * y s)| ≤ L * N s := by
    intro s hs
    have h1 := hM1 s hs; have h2 := hM2 s hs
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : |p s + q s| ≤ L := (abs_add_le _ _).trans (add_le_add h1 h2)
    have h4 : 2 * |x s * y s| ≤ N s := by
      rw [abs_mul]; have := sq_nonneg (|x s| - |y s|)
      simp only [hN]; nlinarith [sq_abs (x s), sq_abs (y s)]
    calc |2 * (p s + q s) * (x s * y s)| = |p s + q s| * (2 * |x s * y s|) := by
          rw [abs_mul, abs_mul, abs_two]; ring
      _ ≤ L * N s := mul_le_mul h3 h4 (by positivity) ((abs_nonneg _).trans h3)
  have hNc : N c = 0 := by simp [hN, xc, yc]
  have hNr : N r ≤ 0 := by
    rcases le_total c r with hcr | hcr
    · rw [uIcc_of_le hcr] at hNb hsub
      have hd : ∀ s ∈ Icc c r, HasDerivAt (fun s => N s * Real.exp (-L * s))
          ((2 * (p s + q s) * (x s * y s) - L * N s) * Real.exp (-L * s)) s := fun s hs => by
        have he : HasDerivAt (fun s => Real.exp (-L * s)) (Real.exp (-L * s) * (-L)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-L)).exp
        refine ((hNd s (hsub hs)).mul he).congr_deriv ?_
        ring
      have anti : AntitoneOn (fun s => N s * Real.exp (-L * s)) (Icc c r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c r)
          (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [(hd s (interior_subset hs)).deriv]
        have := (le_abs_self _).trans (hNb s (interior_subset hs))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have := anti (left_mem_Icc.2 hcr) (right_mem_Icc.2 hcr) hcr
      simp only [hNc, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
    · rw [uIcc_of_ge hcr] at hNb hsub
      have hd : ∀ s ∈ Icc r c, HasDerivAt (fun s => N s * Real.exp (L * s))
          ((2 * (p s + q s) * (x s * y s) + L * N s) * Real.exp (L * s)) s := fun s hs => by
        have he : HasDerivAt (fun s => Real.exp (L * s)) (Real.exp (L * s) * L) s := by
          simpa using ((hasDerivAt_id s).const_mul L).exp
        refine ((hNd s (hsub hs)).mul he).congr_deriv ?_
        ring
      have mono : MonotoneOn (fun s => N s * Real.exp (L * s)) (Icc r c) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r c)
          (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        rw [(hd s (interior_subset hs)).deriv]
        have := (neg_le_abs _).trans (hNb s (interior_subset hs))
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have := mono (left_mem_Icc.2 hcr) (right_mem_Icc.2 hcr) hcr
      simp only [hNc, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  have : x r ^ 2 ≤ 0 := by have := sq_nonneg (y r); simp only [hN] at hNr; linarith
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

lemma int_pos {U : Set ℝ} (hU : IsOpen U) {g : ℝ → ℝ} (hg : ContinuousOn g U)
    (h0 : ∀ r ∈ U, 0 ≤ g r) (hi : IntegrableOn g U) {c : ℝ} (hc : c ∈ U) (hgc : 0 < g c) :
    0 < ∫ r in U, g r := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hU.measurableSet).mono h0) hi]
  have ho := hg.isOpen_inter_preimage hU isOpen_Ioi (t := Ioi (0:ℝ))
  refine lt_of_lt_of_le (ho.measure_pos volume ⟨c, hc, hgc⟩) (measure_mono ?_)
  exact fun r hr => ⟨ne_of_gt hr.2, hr.1⟩

lemma split3 {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ r in Ioi 0, F r = (∫ r in (0:ℝ)..a, F r) + (∫ r in a..b, F r) + ∫ r in Ioi b, F r := by
  rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le hab.le]
  have e1 : Ioi (0:ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
  have e2 : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab.le).symm
  have i1 : IntegrableOn F (Ioi a) := hF.mono_set (Ioi_subset_Ioi ha.le)
  rw [e1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hF.mono_set Ioc_subset_Ioi_self) i1, e2, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (i1.mono_set Ioc_subset_Ioi_self)
    (i1.mono_set (Ioi_subset_Ioi hab.le)), add_assoc]

/-- the piecewise test function -/
noncomputable def pw (x : ℝ → ℝ) (a b α β : ℝ) (r : ℝ) : ℝ :=
  if r ≤ a then α * x r else if r ≤ b then β * x r else 0

lemma pw_adm {x : ℝ → ℝ} (hx : Adm x) {a b : ℝ} (ha : 0 < a) (hab : a < b) (xa : x a = 0)
    (xb : x b = 0) (α β : ℝ) : Adm (pw x a b α β) := by
  constructor
  · unfold pw
    refine ContinuousOn.if ?_ (((hx.1.const_smul α)).mono inter_subset_left)
      ((ContinuousOn.if ?_ (((hx.1.const_smul β)).mono inter_subset_left)
        continuousOn_const).mono inter_subset_left)
    · rintro r ⟨_, hr⟩
      have : r = a := by
        have := frontier_le_subset_eq continuous_id continuous_const hr; exact this
      subst this; simp [xa, hab.le]
    · rintro r ⟨_, hr⟩
      have : r = b := by
        have := frontier_le_subset_eq continuous_id continuous_const hr; exact this
      subst this; simp [xb]
  · obtain ⟨C, hC0, hC⟩ := hx.C0
    refine ⟨(|α| + |β|) * C, fun r hr => ?_⟩
    have h1 : |α * x r| ≤ |α| * (C / (1 + r)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC r hr) (abs_nonneg _)
    have h2 : |β * x r| ≤ |β| * (C / (1 + r)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC r hr) (abs_nonneg _)
    have h3 : 0 ≤ |α| * (C / (1 + r)) := by positivity
    have h4 : 0 ≤ |β| * (C / (1 + r)) := by positivity
    have e : (|α| + |β|) * C / (1 + r) = |α| * (C / (1 + r)) + |β| * (C / (1 + r)) := by ring
    rw [e]
    unfold pw
    split_ifs
    · linarith
    · linarith
    · simpa using add_nonneg h3 h4

/-- primitive of `u * pw x` piece by piece -/
lemma cum_pw {u x : ℝ → ℝ} {a b α β : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : Dom (fun s => u s * x s)) (hd' : Dom (fun s => u s * pw x a b α β s)) :
    (∀ r, 0 < r → r ≤ a → cum (fun s => u s * pw x a b α β s) r = α * cum (fun s => u s * x s) r) ∧
    (∀ r, a ≤ r → r ≤ b → cum (fun s => u s * pw x a b α β s) r =
      α * cum (fun s => u s * x s) a
        + β * (cum (fun s => u s * x s) r - cum (fun s => u s * x s) a)) ∧
    (∀ r, b ≤ r → cum (fun s => u s * pw x a b α β s) r =
      α * cum (fun s => u s * x s) a
        + β * (cum (fun s => u s * x s) b - cum (fun s => u s * x s) a)) := by
  have p1 : ∀ r, 0 < r → r ≤ a →
      cum (fun s => u s * pw x a b α β s) r = α * cum (fun s => u s * x s) r := by
    intro r hr hra
    unfold cum
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.le] at hs
    simp only [pw, ite_eq_left (hs.2.trans hra)]; ring
  have p2 : ∀ r, a ≤ r → r ≤ b → cum (fun s => u s * pw x a b α β s) r =
      α * cum (fun s => u s * x s) a
        + β * (cum (fun s => u s * x s) r - cum (fun s => u s * x s) a) := by
    intro r har hrb
    have h0r : 0 ≤ r := ha.le.trans har
    have e1 : cum (fun s => u s * pw x a b α β s) r = cum (fun s => u s * pw x a b α β s) a +
        ∫ s in a..r, u s * pw x a b α β s :=
      (intervalIntegral.integral_add_adjacent_intervals (hd'.ii le_rfl ha.le)
        (hd'.ii ha.le h0r)).symm
    have e2 : cum (fun s => u s * x s) r - cum (fun s => u s * x s) a = ∫ s in a..r, u s * x s :=
      intervalIntegral.integral_interval_sub_left (hd.ii le_rfl h0r) (hd.ii le_rfl ha.le)
    rw [e1, e2, p1 a ha le_rfl, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le har] at hs
    simp only [pw, ite_eq_right (not_le.2 hs.1), ite_eq_left (hs.2.trans hrb)]; ring
  refine ⟨p1, p2, fun r hbr => ?_⟩
  have h0b : 0 ≤ b := ha.le.trans hab.le
  have e1 : cum (fun s => u s * pw x a b α β s) r = cum (fun s => u s * pw x a b α β s) b +
      ∫ s in b..r, u s * pw x a b α β s :=
    (intervalIntegral.integral_add_adjacent_intervals (hd'.ii le_rfl h0b)
      (hd'.ii h0b (h0b.trans hbr))).symm
  have e3 : ∫ s in b..r, u s * pw x a b α β s = 0 := by
    rw [← intervalIntegral.integral_zero (a := b) (b := r) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le hbr] at hs
    simp only [pw, ite_eq_right (not_le.2 (hab.trans hs.1)), ite_eq_right (not_le.2 hs.1), mul_zero]
  rw [e1, e3, add_zero, p2 b hab.le le_rfl]

lemma no_two_zeros {ψ x : ℝ → ℝ} (hψ : IsProfile ψ)
    (hmax : ∀ f, Adm f → energy f * mass ψ ≤ mass f ^ 2) (hx : Adm x)
    (hxd : ∀ r, 0 < r → HasDerivAt x
      (-(4 * flux ψ r / r ^ 2 * cum (fun s => ψ s * x s * sig s) r)) r)
    {r₁ : ℝ} (h1 : 0 < r₁) (hne : x r₁ ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (xa : x a = 0) (xb : x b = 0) : False := by
  have hb : 0 < b := ha.trans hab
  have dJ := hψ.adm.dom2 hψ.adm
  have dj := hψ.adm.dom2 hx
  have cJ : ContinuousOn (flux ψ) (Ioi 0) :=
    fun r hr => (cum_deriv dJ hr).continuousAt.continuousWithinAt
  set j := cum (fun s => ψ s * x s * sig s) with hj
  have hjd : ∀ r, 0 < r → HasDerivAt j (ψ r * sig r * x r) r := fun r hr =>
    (cum_deriv dj hr).congr_deriv (by ring)
  have hp : ContinuousOn (fun r => -(4 * flux ψ r / r ^ 2)) (Ioi 0) :=
    ((continuousOn_const.mul cJ).div (by fun_prop) (fun r hr => (pow_pos hr 2).ne')).neg
  have jne : ∀ c, 0 < c → x c = 0 → j c ≠ 0 := fun c hc xc yc =>
    hne (unique_zero hp (hψ.adm.1.mul sig_cont)
      (fun r hr => (hxd r hr).congr_deriv (by ring)) hjd hc xc yc r₁ h1)
  have ja := jne a ha xa
  have jb := jne b hb xb
  -- coefficients
  have dq : Dom (fun s => ψ s * (ψ s * x s * sig s)) := by
    simpa only [mul_comm] using dj.mulAdm hψ.adm
  set q := cum (fun s => ψ s * (ψ s * x s * sig s)) with hq
  obtain ⟨α, β, hαβ, hne'⟩ : ∃ α β : ℝ, α * q a + β * (q b - q a) = 0 ∧ ¬ (α = 0 ∧ β = 0) := by
    by_cases h : q a = 0 ∧ q b - q a = 0
    · exact ⟨1, 1, by linarith [h.1, h.2], by norm_num⟩
    · refine ⟨q b - q a, -q a, by ring, fun h' => h ⟨by linarith [h'.2], h'.1⟩⟩
  set z := pw x a b α β with hz
  have zadm : Adm z := pw_adm hx ha hab xa xb α β
  have dz := hψ.adm.dom2 zadm
  have dqz : Dom (fun s => ψ s * (ψ s * z s * sig s)) := by
    simpa only [mul_comm] using dz.mulAdm hψ.adm
  have z1 : ∀ r, r ≤ a → z r = α * x r := fun r h => by simp [hz, pw, h]
  have z2 : ∀ r, a < r → r ≤ b → z r = β * x r := fun r h h' => by
    simp [hz, pw, h', not_le.2 h]
  have z3 : ∀ r, b < r → z r = 0 := fun r h => by
    simp [hz, pw, not_le.2 h, not_le.2 (hab.trans h)]
  -- orthogonality
  have orth : ∫ r in Ioi 0, ψ r * (ψ r * z r * sig r) = 0 := by
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 dqz.integrable tendsto_id
    have hc := (cum_pw (u := fun s => ψ s * ψ s * sig s) (x := x) (α := α) (β := β) ha hab
      (by convert dq using 2; ring) (by convert dqz using 2; ring)).2.2
    have e1 : (fun s => ψ s * ψ s * sig s * x s) = fun s => ψ s * (ψ s * x s * sig s) := by
      funext s; ring
    have e2 : (fun s => ψ s * ψ s * sig s * pw x a b α β s) =
        fun s => ψ s * (ψ s * z s * sig s) := by
      funext s; rw [hz]; ring
    rw [e1, e2, ← hq, hαβ] at hc
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop b] with r hr using (hc r hr).symm
  have key := second_order hψ hmax zadm orth
  set jz := cum (fun s => ψ s * z s * sig s) with hjz
  have cz := cum_pw (u := fun s => ψ s * sig s) (x := x) (α := α) (β := β) ha hab
      (by convert dj using 2; ring) (by convert dz using 2; ring)
  have e1 : (fun s => ψ s * sig s * x s) = fun s => ψ s * x s * sig s := by funext s; ring
  have e2 : (fun s => ψ s * sig s * pw x a b α β s) = fun s => ψ s * z s * sig s := by
    funext s; rw [hz]; ring
  rw [e1, e2, ← hj, ← hjz] at cz
  obtain ⟨c1, c2, c3⟩ := cz
  -- the quadratic form, piece by piece
  have I1 := (dom_ccc dJ dz dz).integrable
  have I2 : IntegrableOn (fun r => ψ r * (z r * z r * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using ((zadm.dom2 zadm).mulAdm hψ.adm).integrable
  set F : ℝ → ℝ := fun r => 4 * (flux ψ r * jz r * jz r / r ^ 2) - ψ r * (z r * z r * sig r) with hF
  have IF : IntegrableOn F (Ioi 0) := (I1.const_mul 4).sub I2
  have tot : ∫ r in Ioi 0, F r ≤ 0 := by
    have : ∫ r in Ioi 0, F r = 4 * (∫ r in Ioi 0, flux ψ r * jz r * jz r / r ^ 2) -
        ∫ r in Ioi 0, ψ r * (z r * z r * sig r) := by
      rw [← integral_const_mul]; exact integral_sub (I1.const_mul 4) I2
    rw [this]; linarith
  rw [split3 IF ha hab] at tot
  set d := (α - β) * j a with hd
  set c := α * j a + β * (j b - j a) with hc
  have iiF : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → IntervalIntegrable F volume s t := by
    intro s t hs ht
    rw [intervalIntegrable_iff]
    exact IF.mono_set fun x hx => lt_of_le_of_lt (le_min hs ht) hx.1
  have hprod : ∀ r, 0 < r → HasDerivAt (fun r => x r * j r)
      (-(4 * flux ψ r / r ^ 2 * j r) * j r + x r * (ψ r * sig r * x r)) r := fun r hr =>
    (hxd r hr).mul (hjd r hr)
  have P1 : ∫ r in (0:ℝ)..a, F r = 0 := by
    have hz0 : (fun r => -α ^ 2 * (x r * j r)) 0 = 0 := by simp [hj, cum]
    have hlim : Tendsto (fun r => -α ^ 2 * (x r * j r)) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨C, hC0, hC⟩ := hx.C0
      have : Tendsto (fun r => x r * j r) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun r => C * |j r|) ?_
          (by simpa using (cum_zero dj).abs.const_mul C)
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : (0:ℝ) < r := hr
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hC r hr').trans (div_le_self hC0 (by linarith)))
          (abs_nonneg _)
      simpa using this.const_mul (-α ^ 2)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
      (f := fun r => -α ^ 2 * (x r * j r)) (f' := F) ?_ ?_ (iiF le_rfl ha.le)
    · rw [this]; simp [xa, hj, cum]
    · intro r hr
      rcases hr.1.eq_or_lt with h | h
      · subst h
        have : ContinuousWithinAt (fun r => -α ^ 2 * (x r * j r)) (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          unfold ContinuousWithinAt
          rw [hz0]; exact hlim
        exact this.mono Icc_subset_Ici_self
      · exact ((hprod r h).const_mul _).continuousAt.continuousWithinAt
    · intro r hr
      refine ((hprod r hr.1).const_mul (-α ^ 2)).congr_deriv ?_
      simp only [hF]; rw [c1 r hr.1 hr.2.le, z1 r hr.2.le]; ring
  have cg : ContinuousOn (fun r => 4 * flux ψ r / r ^ 2) (Ioi 0) :=
    (continuousOn_const.mul cJ).div (by fun_prop) (fun r hr => (pow_pos hr 2).ne')
  have ig : IntervalIntegrable (fun r => 4 * flux ψ r / r ^ 2) volume a b :=
    (cg.mono fun r hr => by
      rw [uIcc_of_le hab.le] at hr; exact lt_of_lt_of_le ha hr.1).intervalIntegrable
  have P2 : ∫ r in a..b, F r = d ^ 2 * ∫ r in a..b, 4 * flux ψ r / r ^ 2 := by
    have h2 : ∫ r in a..b, (F r - d ^ 2 * (4 * flux ψ r / r ^ 2)) = 0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        (f := fun r => -β ^ 2 * (x r * j r) - 2 * β * d * x r)
        (f' := fun r => F r - d ^ 2 * (4 * flux ψ r / r ^ 2)) ?_ ?_
        ((iiF ha.le hb.le).sub (ig.const_mul _))
      · rw [this]; simp [xa, xb]
      · intro r hr
        have h : 0 < r := lt_of_lt_of_le ha hr.1
        exact (((hprod r h).const_mul _).sub
          ((hxd r h).const_mul _)).continuousAt.continuousWithinAt
      · intro r hr
        have h : 0 < r := ha.trans hr.1
        refine (((hprod r h).const_mul (-β ^ 2)).sub
          ((hxd r h).const_mul (2 * β * d))).congr_deriv ?_
        simp only [hF]; rw [c2 r hr.1.le hr.2.le, z2 r hr.1 hr.2.le, hd]; ring
    rw [intervalIntegral.integral_sub (iiF ha.le hb.le) (ig.const_mul _),
      intervalIntegral.integral_const_mul] at h2
    linarith
  have Jpos : ∀ r, 0 < r → 0 < flux ψ r := fun r hr => flux_pos hψ hr
  have G2 : 0 < ∫ r in a..b, 4 * flux ψ r / r ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ig (fun r hr => ?_) hab
    have h : 0 < r := ha.trans hr.1
    have := Jpos r h; positivity
  have F3 : ∀ r ∈ Ioi b, F r = c ^ 2 * (4 * flux ψ r / r ^ 2) := by
    intro r hr
    have hr' : b < r := hr
    simp only [hF]; rw [c3 r hr'.le, z3 r hr']; ring
  have P3 : 0 ≤ ∫ r in Ioi b, F r := setIntegral_nonneg measurableSet_Ioi fun r hr => by
    have h : 0 < r := hb.trans hr
    have := Jpos r h; rw [F3 r hr]; positivity
  have IFb : IntegrableOn F (Ioi b) := IF.mono_set (Ioi_subset_Ioi hb.le)
  have d0 : d = 0 := by
    by_contra h
    have := mul_pos (pow_pos (abs_pos.2 h) 2) G2
    rw [sq_abs] at this
    rw [P1, P2] at tot; linarith
  have c0 : c = 0 := by
    by_contra h
    have hcp : 0 < c ^ 2 := by positivity
    have cont : ContinuousOn F (Ioi b) := by
      refine (continuousOn_const.mul (cg.mono (Ioi_subset_Ioi hb.le))).congr F3
    have hb1 : b + 1 ∈ Ioi b := by simp
    have := int_pos isOpen_Ioi cont (fun r hr => by
      have h : 0 < r := hb.trans hr
      have := Jpos r h; rw [F3 r hr]; positivity) IFb hb1 (by
      have h : 0 < b + 1 := by linarith
      have := Jpos _ h; rw [F3 _ hb1]; positivity)
    rw [P1, P2, d0] at tot; norm_num at tot; linarith
  have h5 : α = β := by
    rcases mul_eq_zero.1 d0 with h | h
    · linarith
    · exact absurd h ja
  have h6 : β * j b = 0 := by rw [hc, h5] at c0; linarith
  have h7 : β = 0 := (mul_eq_zero.1 h6).resolve_right jb
  exact hne' ⟨h5.trans h7, h7⟩

/-! ### Assembly -/

lemma const_sign {x : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S) (hx : ContinuousOn x S)
    (h : ∀ r ∈ S, x r ≠ 0) : (∀ r ∈ S, 0 ≤ x r) ∨ (∀ r ∈ S, x r ≤ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ := hcon
  obtain ⟨c, hc, h3⟩ := hS.intermediate_value ha hb hx ⟨h1.le, h2.le⟩
  exact h c hc h3

lemma not_signed {ψ x : ℝ → ℝ} (hψ : IsProfile ψ) (hx : Adm x)
    (orth : ∫ r in Ioi 0, ψ r * (ψ r * x r * sig r) = 0) {r₁ : ℝ} (h1 : 0 < r₁) (hne : x r₁ ≠ 0)
    (h : ∀ r, 0 < r → 0 ≤ x r) : False := by
  have dq : Dom (fun s => ψ s * (ψ s * x s * sig s)) := by
    simpa only [mul_comm] using (hψ.adm.dom2 hx).mulAdm hψ.adm
  refine (int_pos isOpen_Ioi dq.1 (fun r hr => ?_) dq.integrable (c := r₁) h1 ?_).ne' orth
  · have := hψ.pos r hr; have := sig_pos hr; have := h r hr; positivity
  · have := hψ.pos r₁ h1; have := sig_pos h1
    have := lt_of_le_of_ne (h r₁ h1) (Ne.symm hne); positivity

lemma Adm.neg' {x : ℝ → ℝ} (hx : Adm x) : Adm (fun r => -x r) := by
  obtain ⟨C, hC⟩ := hx.2
  exact ⟨hx.1.neg, C, fun r hr => by rw [abs_neg]; exact hC r hr⟩

/-- **Radial nondegeneracy** (Steps 1-3). Let `ψ` be a positive radial profile which satisfies the
inequality `E(f) m(ψ) ≤ m(f)^2` expressing its minimality. Then the linearisation `T` of the double
step at `ψ` has no eigenfunction with eigenvalue `1` orthogonal to `ψ`: every `x = O(1/(1+r))` with
`x' = - (2 J_ψ / r^2) ∫_0^r 2 ψ x σ` and `∫ ψ^2 x σ = 0` vanishes. -/
theorem nondegenerate {ψ x : ℝ → ℝ} (hψ : IsProfile ψ)
    (hmax : ∀ f, Adm f → energy f * mass ψ ≤ mass f ^ 2) (hx : Adm x)
    (heig : ∀ r, 0 < r → HasDerivAt x
      (-(2 * flux ψ r / r ^ 2 * ∫ s in (0:ℝ)..r, 2 * ψ s * x s * sig s)) r)
    (horth : ∫ r in Ioi (0:ℝ), ψ r ^ 2 * x r * sig r = 0) : ∀ r, 0 < r → x r = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r₁, h1, hne⟩ := hcon
  have hxd : ∀ r, 0 < r → HasDerivAt x
      (-(4 * flux ψ r / r ^ 2 * cum (fun s => ψ s * x s * sig s) r)) r := fun r hr => by
    refine (heig r hr).congr_deriv ?_
    have : ∫ s in (0:ℝ)..r, 2 * ψ s * x s * sig s = 2 * cum (fun s => ψ s * x s * sig s) r := by
      unfold cum; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [this]; ring
  have orth : ∫ r in Ioi 0, ψ r * (ψ r * x r * sig r) = 0 := by
    refine Eq.trans ?_ horth
    exact integral_congr_ae (Eventually.of_forall fun r => by beta_reduce; ring)
  have hxd' : ∀ r, 0 < r → HasDerivAt (fun r => -x r)
      (-(4 * flux ψ r / r ^ 2 * cum (fun s => ψ s * -x s * sig s) r)) r := fun r hr => by
    refine (hxd r hr).neg.congr_deriv ?_
    have : cum (fun s => ψ s * -x s * sig s) r = -cum (fun s => ψ s * x s * sig s) r := by
      unfold cum; rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    rw [this]; ring
  have orth' : ∫ r in Ioi 0, ψ r * (ψ r * -x r * sig r) = 0 := by
    have := congrArg Neg.neg orth
    rw [← integral_neg, neg_zero] at this
    refine Eq.trans ?_ this
    exact integral_congr_ae (Eventually.of_forall fun r => by beta_reduce; ring)
  have hne' : -x r₁ ≠ 0 := neg_ne_zero.2 hne
  -- a zero exists
  obtain ⟨r₀, h0, hr0⟩ : ∃ r₀, 0 < r₀ ∧ x r₀ = 0 := by
    by_contra hno
    push Not at hno
    rcases const_sign isPreconnected_Ioi hx.1 hno with h | h
    · exact not_signed hψ hx orth h1 hne h
    · exact not_signed hψ hx.neg' orth' h1 hne' fun r hr => neg_nonneg.2 (h r hr)
  have uniq : ∀ r, 0 < r → r ≠ r₀ → x r ≠ 0 := by
    intro r hr hrr h
    rcases lt_or_gt_of_ne hrr with h' | h'
    · exact no_two_zeros hψ hmax hx hxd h1 hne hr h' h hr0
    · exact no_two_zeros hψ hmax hx hxd h1 hne h0 h' hr0 h
  have h10 : r₁ ≠ r₀ := fun h => hne (h ▸ hr0)
  have sl := const_sign (S := Ioo 0 r₀) isPreconnected_Ioo (hx.1.mono fun r hr => hr.1)
    fun r hr => uniq r hr.1 hr.2.ne
  have su := const_sign (S := Ioi r₀) isPreconnected_Ioi (hx.1.mono (Ioi_subset_Ioi h0.le))
    fun r hr => uniq r (h0.trans hr) (ne_of_gt hr)
  rcases sl with sl | sl <;> rcases su with su | su
  · refine not_signed hψ hx orth h1 hne fun r hr => ?_
    rcases lt_trichotomy r r₀ with h | h | h
    · exact sl r ⟨hr, h⟩
    · rw [h, hr0]
    · exact su r h
  · exact step3 hψ hx hxd h0 (fun r hr h => sl r ⟨hr, h⟩) su h1 h10 hne
  · exact step3 hψ hx.neg' hxd' h0 (fun r hr h => neg_nonneg.2 (sl r ⟨hr, h⟩))
      (fun r h => neg_nonpos.2 (su r h)) h1 h10 hne'
  · refine not_signed hψ hx.neg' orth' h1 hne' fun r hr => neg_nonneg.2 ?_
    rcases lt_trichotomy r r₀ with h | h | h
    · exact sl r ⟨hr, h⟩
    · rw [h, hr0]
    · exact su r h

/-! ### The energy inequality from minimality -/

/-- Radial energy `∫ |∇χ|^{3/2}` in the variable `r` (up to the factor `2π`): `∫ r |χ'|^{3/2} dr`. -/
noncomputable def dirichlet (χ : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r * |deriv χ r| ^ (3 / 2 : ℝ)

lemma rpow_flux {J r : ℝ} (hr : 0 < r) (hJ : 0 ≤ J) :
    r * |-(J ^ 2 / r ^ 2)| ^ (3 / 2 : ℝ) = J ^ 3 / r ^ 2 := by
  have h : 0 ≤ J / r := by positivity
  rw [abs_neg, ← div_pow, abs_of_nonneg (by positivity), ← Real.rpow_natCast (J / r) 2,
    ← Real.rpow_mul h, show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  field_simp

lemma flux_nonneg (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : 0 ≤ flux f r := by
  unfold flux cum
  rw [intervalIntegral.integral_of_le hr.le]
  exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
    mul_nonneg (mul_self_nonneg (f s)) (sig_pos hs.1).le

lemma dirichlet_of_flux {f χ : ℝ → ℝ}
    (h : ∀ r, 0 < r → HasDerivAt χ (-(flux f r ^ 2 / r ^ 2)) r) : dirichlet χ = energy f := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [(h r hr).deriv, rpow_flux hr (flux_nonneg f hr)]

/-- `R f`: a decaying function with derivative `- J_f^2 / r^2` -/
lemma exists_R {f : ℝ → ℝ} (hf : Adm f) : ∃ χ, Adm χ ∧ (∀ r, 0 < r → 0 ≤ χ r) ∧
    ∀ r, 0 < r → HasDerivAt χ (-(flux f r ^ 2 / r ^ 2)) r := by
  have dJ := hf.dom2 hf
  obtain ⟨B, hB0, hB⟩ := cum_bdd dJ
  have cJ : ContinuousOn (flux f) (Ioi 0) :=
    fun r hr => (cum_deriv dJ hr).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun r => flux f r ^ 2 / r ^ 2 with hg
  have gb : ∀ r, 0 < r → |g r| ≤ B ^ 2 / (1 + r) ^ 2 := by
    intro r hr
    rw [hg]; beta_reduce
    rw [abs_div, abs_pow, abs_of_pos (pow_pos hr 2)]
    calc |flux f r| ^ 2 / r ^ 2 ≤ (B * (r / (1 + r))) ^ 2 / r ^ 2 := by
          gcongr; exact hB r hr
      _ = _ := by field_simp
  have dg : Dom g := ⟨(cJ.pow 2).div (by fun_prop) (fun r hr => (pow_pos hr 2).ne'), B ^ 2, gb⟩
  have eq : ∀ r, 0 < r → (∫ s in Ioi 0, g s) - cum g r = ∫ s in Ioi r, g s := by
    intro r hr
    have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := r) dg.integrable
      (dg.integrable.mono_set (Ioi_subset_Ioi hr.le))
    unfold cum; linarith
  refine ⟨fun r => (∫ s in Ioi 0, g s) - cum g r, ⟨fun r hr => ?_, B ^ 2, fun r hr => ?_⟩,
    fun r hr => ?_, fun r hr => ?_⟩
  · exact (continuousAt_const.sub (cum_deriv dg hr).continuousAt).continuousWithinAt
  · beta_reduce
    rw [eq r hr]
    have hint : IntegrableOn (fun s : ℝ => B ^ 2 * (1 / (1 + s) ^ 2)) (Ioi r) :=
      (base_int.mono_set (Ioi_subset_Ioi hr.le)).const_mul _
    have h2 : ∫ s in Ioi r, B ^ 2 * (1 / (1 + s) ^ 2) = B ^ 2 / (1 + r) := by
      rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun s hs => base_deriv (hr.le.trans hs)) (base_int.mono_set (Ioi_subset_Ioi hr.le))
        base_tendsto]
      field_simp; ring
    rw [← h2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    rw [Real.norm_eq_abs, mul_one_div]; exact gb s (hr.trans hs)
  · beta_reduce
    rw [eq r hr]
    exact setIntegral_nonneg measurableSet_Ioi fun s _ => by positivity
  · exact ((cum_deriv dg hr).const_sub _)

/-- `ψ` minimises `∫|∇χ|^{3/2} / (∫|χ|^3)^{1/2}` among decaying nonnegative radial functions of
finite energy (the inequality is squared, so that no quotient occurs). Finite energy is required
explicitly, because Lean gives a non-integrable function the integral `0`. -/
def IsRadialMinimizer (ψ : ℝ → ℝ) : Prop :=
  ∀ χ, Adm χ → (∀ r, 0 < r → 0 ≤ χ r) → (∀ r, 0 < r → DifferentiableAt ℝ χ r) →
    IntegrableOn (fun r => r * |deriv χ r| ^ (3 / 2 : ℝ)) (Ioi 0) →
    dirichlet ψ ^ 2 * mass χ ≤ dirichlet χ ^ 2 * mass ψ

lemma mass_pos {ψ : ℝ → ℝ} (hψ : IsProfile ψ) : 0 < mass ψ := by
  have dc := (hψ.adm.abs'.dom2 hψ.adm.abs').mulAdm hψ.adm.abs'
  have : mass ψ = ∫ r in Ioi 0, |ψ r| * |ψ r| * sig r * |ψ r| :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [this]
  refine int_pos isOpen_Ioi dc.1 (fun r hr => ?_) dc.integrable (c := 1) (by simp) ?_
  · have := sig_pos hr; positivity
  · have := sig_pos one_pos; have := abs_pos.2 (hψ.pos 1 one_pos).ne'; positivity

lemma max_of_min {ψ : ℝ → ℝ} (hψ : IsProfile ψ) (hmin : IsRadialMinimizer ψ) :
    ∀ f, Adm f → energy f * mass ψ ≤ mass f ^ 2 := by
  intro f hf
  have dJψ := hψ.adm.dom2 hψ.adm
  have hI : dirichlet ψ = mass ψ := by
    rw [dirichlet_of_flux hψ.ode]
    have e0 := ibp_profile hψ dJψ
    have h1 : mass ψ = ∫ r in Ioi 0, ψ r * (ψ r * ψ r * sig r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp only [abs_of_pos (hψ.pos r hr)]; ring
    rw [h1, e0]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by
      simp only [flux]; ring
  have hIp := mass_pos hψ
  obtain ⟨χ, hχ, hχ0, hχd⟩ := exists_R hf
  have dJ := hf.dom2 hf
  have hfin : IntegrableOn (fun r => r * |deriv χ r| ^ (3 / 2 : ℝ)) (Ioi 0) := by
    refine (dom_ccc dJ dJ dJ).integrable.congr_fun (fun r hr => ?_) measurableSet_Ioi
    beta_reduce
    rw [(hχd r hr).deriv, rpow_flux hr (flux_nonneg f hr)]
    simp only [flux]; ring
  have h1 := hmin χ hχ hχ0 (fun r hr => (hχd r hr).differentiableAt) hfin
  rw [hI, dirichlet_of_flux hχd] at h1
  have hX : mass ψ * mass χ ≤ energy f ^ 2 := by
    have : mass ψ * (mass ψ * mass χ) ≤ mass ψ * energy f ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hIp
  -- `E(f) = ∫ χ f^2 σ`
  have i1 := (dom_ccc dJ dJ dJ).integrable
  have hE : ∫ r in Ioi 0, χ r * (f r * f r * sig r) = energy f := by
    rw [ibp hχ dJ hχd, ← integral_neg]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [flux]; ring
    · refine i1.neg.congr (Eventually.of_forall fun r => ?_)
      simp only [Pi.neg_apply, flux]; ring
  have m1 : IntegrableOn (fun r => χ r * (f r * f r * sig r)) (Ioi 0) := by
    simpa only [mul_comm] using (dJ.mulAdm hχ).integrable
  have cub : ∀ {g : ℝ → ℝ}, Adm g → IntegrableOn (fun r => |g r| ^ 3 * sig r) (Ioi 0) := by
    intro g hg
    refine ((hg.abs'.dom2 hg.abs').mulAdm hg.abs').integrable.congr
      (Eventually.of_forall fun r => ?_)
    ring
  have young : ∀ t : ℝ, 0 < t → 3 * t ^ 2 * energy f ≤ 2 * t ^ 3 * mass f + mass χ := by
    intro t ht
    have e : 2 * t ^ 3 * mass f + mass χ =
        ∫ r in Ioi 0, (2 * t ^ 3 * (|f r| ^ 3 * sig r) + |χ r| ^ 3 * sig r) := by
      unfold mass
      rw [← integral_const_mul]
      exact (integral_add ((cub hf).const_mul _) (cub hχ)).symm
    rw [e, ← hE, ← integral_const_mul]
    refine setIntegral_mono_on (m1.const_mul _) (((cub hf).const_mul _).add (cub hχ))
      measurableSet_Ioi fun r hr => ?_
    have s := sig_pos hr
    have h0 := hχ0 r hr
    rw [abs_of_nonneg h0]
    have key : 3 * t ^ 2 * (χ r * |f r| ^ 2) ≤ 2 * t ^ 3 * |f r| ^ 3 + χ r ^ 3 := by
      have ha : 0 ≤ t * |f r| := by positivity
      nlinarith [mul_nonneg (add_nonneg (mul_nonneg zero_le_two ha) h0)
        (sq_nonneg (t * |f r| - χ r))]
    rw [sq_abs] at key
    have := mul_le_mul_of_nonneg_right key s.le
    linarith
  have hM : 0 ≤ mass f :=
    setIntegral_nonneg measurableSet_Ioi fun r hr => by have := sig_pos hr; positivity
  have hEn : 0 ≤ energy f := setIntegral_nonneg measurableSet_Ioi fun r hr => by
    have := flux_nonneg f hr; positivity
  rcases hEn.eq_or_lt with h | hEp
  · rw [← h, zero_mul]; positivity
  have Y : ∀ t : ℝ, 0 < t →
      mass ψ * (3 * t ^ 2 * energy f) ≤ mass ψ * (2 * t ^ 3 * mass f) + energy f ^ 2 := by
    intro t ht
    have := mul_le_mul_of_nonneg_left (young t ht) hIp.le
    linarith
  rcases hM.eq_or_lt with h | hMp
  · exfalso
    have ht : 0 < 1 + energy f / mass ψ := by positivity
    have := Y _ ht
    rw [← h] at this
    have h2 : energy f = energy f / mass ψ * mass ψ := by field_simp
    set q := energy f / mass ψ with hq
    have hq0 : 0 < q := by positivity
    rw [h2] at this
    have : 0 < q * mass ψ ^ 2 * (3 * (1 + q) ^ 2 - q) := by
      have : 0 < 3 * (1 + q) ^ 2 - q := by nlinarith
      positivity
    nlinarith
  · have := Y (energy f / mass f) (by positivity)
    have e1 : mass ψ * (3 * (energy f / mass f) ^ 2 * energy f) -
        mass ψ * (2 * (energy f / mass f) ^ 3 * mass f) =
        energy f ^ 2 * (energy f * mass ψ) / mass f ^ 2 := by field_simp; ring
    have e2 : energy f ^ 2 * (energy f * mass ψ) / mass f ^ 2 ≤ energy f ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at e2
    exact le_of_mul_le_mul_left e2 (by positivity)

/-- **Radial nondegeneracy of the minimiser**, from minimality among radial functions. -/
theorem nondegenerate_of_minimizer {ψ x : ℝ → ℝ} (hψ : IsProfile ψ)
    (hmin : IsRadialMinimizer ψ) (hx : Adm x)
    (heig : ∀ r, 0 < r → HasDerivAt x
      (-(2 * flux ψ r / r ^ 2 * ∫ s in (0:ℝ)..r, 2 * ψ s * x s * sig s)) r)
    (horth : ∫ r in Ioi (0:ℝ), ψ r ^ 2 * x r * sig r = 0) : ∀ r, 0 < r → x r = 0 :=
  nondegenerate hψ (max_of_min hψ hmin) hx heig horth

#print axioms nondegenerate_of_minimizer
end Swarm
