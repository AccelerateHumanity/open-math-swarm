import Mathlib

/-!
# Phase-corrected gradients on `W^{s,p}`: the optimal range is `s < 1 + 1/p` (or `s = 1`)

Problem 1 of L. E. Hientzsch, R. Scandone, R. Wegner, *Boundedness and continuity of
phase-corrected gradients on Sobolev spaces*, arXiv:2610.35584.

Sufficiency rests on the inequality `∫ |g|^p (|g|/|ψ|)^T ≤ C [g]^p`, `g = ∂_j ψ`, `T = (s-1)p < 1`
(`hardy_trunc`), proved along lines by an absorption argument. Necessity uses `x_1 χ(x)`.
-/

namespace Swarm

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `g = (g_1, …, g_d)` is the weak gradient of `ψ : ℝ^d → ℂ`: both are locally integrable and
`∫ ψ ∂_i φ = - ∫ g_i φ` for all real test functions `φ ∈ C_c^∞(ℝ^d)`. -/
def IsWeakGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) : Prop :=
  LocallyIntegrable ψ ∧ ∀ i, LocallyIntegrable (g i) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x
        = - ∫ x, ((φ x : ℝ) : ℂ) * g i x

/-- The `i`-th component of the phase-corrected gradient `conj ψ ∇ψ / |ψ|`, equal to `0` on
`{ψ = 0}` (formula (1.5) of the paper), where `g` is a weak gradient of `ψ`. -/
noncomputable def phaseGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) :
    E d → ℂ :=
  fun x => if ψ x = 0 then 0 else (starRingEnd ℂ) (ψ x) * g i x / (‖ψ x‖ : ℂ)

/-- The Sobolev-Slobodeckij seminorm of order `σ ∈ (0,1)`, that is the `L^p(ℝ^d × ℝ^d)` norm of
`|f x - f y| / |x - y| ^ (d/p + σ)` (the Hölder seminorm for `p = ∞`, where `d/p = 0`);
by convention it is `0` for `σ = 0`. -/
noncomputable def slobodeckij {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  if σ = 0 then 0 else
    eLpNorm (fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ))
      p (volume.prod volume)

/-- The norm of `W^{m+σ,p}(ℝ^d; ℂ)`, `m ∈ ℕ`, `σ ∈ [0,1)`, with value `∞` if the function
is not in the space. The weak gradient is unique a.e.; the infimum over an empty set is `∞`. -/
noncomputable def sobolevNormAux {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) : ℕ → (E d → ℂ) → ℝ≥0∞
  | 0, f => eLpNorm f p volume + slobodeckij σ p f
  | m + 1, f => eLpNorm f p volume +
      ⨅ (g : Fin d → E d → ℂ) (_ : IsWeakGrad f g), ∑ i, sobolevNormAux σ p m (g i)

/-- The norm of `W^{s,p}(ℝ^d; ℂ)` for real `s ≥ 0`. -/
noncomputable def sobolevNorm {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  sobolevNormAux (Int.fract s) p ⌊s⌋₊ f

/-- The phase-corrected gradient is bounded from `W^{s,p}(ℝ^d; ℂ)` into `W^{s-1,p}(ℝ^d; ℂ^d)`:
its norm is at most a constant times the norm of `ψ`. (The map is positively homogeneous of
degree one, so this is the same as mapping bounded sets to bounded sets.) -/
def PhaseGradBounded (d : ℕ) (s : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ), IsWeakGrad ψ g →
    sobolevNorm s p ψ < ⊤ →
      ∑ i, sobolevNorm (s - 1) p (phaseGrad ψ g i) ≤ C * sobolevNorm s p ψ

/-- measure of the good set on a line through a bad point -/
lemma line_good {p T M ρ : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) (hM : 1 ≤ M) (hρ : 0 < ρ)
    {φ U : ℝ → ℂ} {φ0 u0 : ℂ} (hφ : Measurable φ) (h0 : φ0 ≠ 0)
    (hU : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), U s - u0 = ∫ r in Ioc 0 s, φ r)
    (hA : ∫⁻ s in Ioi (0:ℝ), ‖φ s - φ0‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T)) ≤
      ENNReal.ofReal ((1 / (4 * M)) ^ p * M ^ (-T) / 4 * (‖φ0‖ ^ p * ρ ^ (-T)))) :
    ENNReal.ofReal (M * ρ / 4) ≤ volume {s : ℝ | s ∈ Ioc (M * ρ / 2) (M * ρ) ∧
      ‖φ s - φ0‖ ≤ 1 / (4 * M) * ‖φ0‖ ∧ ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2} := by
  have hn : 0 < ‖φ0‖ := norm_pos_iff.2 h0
  have hM0 : 0 < M := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = M * ρ := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (4 * M) * ‖φ0‖ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hmeas : Measurable fun s => ‖φ s - φ0‖ₑ ^ p := by fun_prop
  -- the L^p bound on `(0, L]`
  have hB : ∫⁻ s in Ioc 0 L, ‖φ s - φ0‖ₑ ^ p ≤ ENNReal.ofReal (η ^ p * (L / 4)) := by
    calc ∫⁻ s in Ioc 0 L, ‖φ s - φ0‖ₑ ^ p
        ≤ ∫⁻ s in Ioc 0 L, ENNReal.ofReal (L ^ (1 + T)) *
            (‖φ s - φ0‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have h1 : 1 ≤ ENNReal.ofReal (L ^ (1 + T)) * ENNReal.ofReal (s ^ (-1 - T)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
            have : s ^ (-1 - T) = (s ^ (1 + T))⁻¹ := by
              rw [← Real.rpow_neg hs.1.le]; congr 1; ring
            rw [this, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hs.1 _)]
            exact Real.rpow_le_rpow hs.1.le hs.2 (by linarith)
          calc ‖φ s - φ0‖ₑ ^ p = 1 * ‖φ s - φ0‖ₑ ^ p := (one_mul _).symm
            _ ≤ (ENNReal.ofReal (L ^ (1 + T)) * ENNReal.ofReal (s ^ (-1 - T))) *
                ‖φ s - φ0‖ₑ ^ p := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (L ^ (1 + T)) * ∫⁻ s in Ioc 0 L,
            (‖φ s - φ0‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T))) := by
          rw [lintegral_const_mul _ (by fun_prop)]
      _ ≤ ENNReal.ofReal (L ^ (1 + T)) *
          ENNReal.ofReal ((1 / (4 * M)) ^ p * M ^ (-T) / 4 * (‖φ0‖ ^ p * ρ ^ (-T))) := by
          gcongr
          refine le_trans (lintegral_mono_set ?_) hA
          exact Ioc_subset_Ioi_self
      _ = ENNReal.ofReal (η ^ p * (L / 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_add hL0, Real.rpow_one, hη, Real.mul_rpow (by positivity) hn.le]
          have : L ^ T * (M ^ (-T) * ρ ^ (-T)) = 1 := by
            rw [← Real.mul_rpow hM0.le hρ.le, ← hL, ← Real.rpow_add hL0]; simp
          linear_combination (L * (1 / (4 * M)) ^ p * ‖φ0‖ ^ p / 4) * this
  -- Chebyshev
  have hCh : volume.restrict (Ioc 0 L) {s | ENNReal.ofReal (η ^ p) ≤ ‖φ s - φ0‖ₑ ^ p}
      ≤ ENNReal.ofReal (L / 4) := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioc 0 L)) hmeas.aemeasurable
      (ENNReal.ofReal (η ^ p))
    have h2 := h1.trans hB
    rw [ENNReal.ofReal_mul (by positivity)] at h2
    exact (ENNReal.mul_le_mul_iff_right (by simp; positivity) ENNReal.ofReal_ne_top).1 h2
  -- L^1 bound
  have hI : ∫⁻ s in Ioc 0 L, ‖φ s - φ0‖ₑ ≤ ENNReal.ofReal (ρ * ‖φ0‖ / 2) := by
    calc ∫⁻ s in Ioc 0 L, ‖φ s - φ0‖ₑ
        ≤ ∫⁻ s in Ioc 0 L, (ENNReal.ofReal η + ENNReal.ofReal (η ^ (1 - p)) * ‖φ s - φ0‖ₑ ^ p) := by
          refine lintegral_mono fun s => ?_
          simp only
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη0.le (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          set a := ‖φ s - φ0‖
          rcases le_total a η with h | h
          · have : 0 ≤ η ^ (1 - p) * a ^ p := by positivity
            linarith
          · have ha : 0 < a := hη0.trans_le h
            have h3 : a ^ (1 - p) ≤ η ^ (1 - p) :=
              Real.rpow_le_rpow_of_nonpos hη0 h (by linarith)
            have h4 : a = a ^ (1 - p) * a ^ p := by rw [← Real.rpow_add ha]; simp
            have h5 : a ^ (1 - p) * a ^ p ≤ η ^ (1 - p) * a ^ p := by gcongr
            linarith
      _ = ENNReal.ofReal η * ENNReal.ofReal L + ENNReal.ofReal (η ^ (1 - p)) *
            ∫⁻ s in Ioc 0 L, ‖φ s - φ0‖ₑ ^ p := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hmeas]
          simp
      _ ≤ ENNReal.ofReal η * ENNReal.ofReal L + ENNReal.ofReal (η ^ (1 - p)) *
            ENNReal.ofReal (η ^ p * (L / 4)) := by gcongr
      _ = ENNReal.ofReal (η * L + η ^ (1 - p) * (η ^ p * (L / 4))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h4 : η ^ (1 - p) * η ^ p = η := by rw [← Real.rpow_add hη0]; simp
          have h5 : η * L = ρ * ‖φ0‖ / 4 := by rw [hη, hL]; field_simp
          have : η * L + η ^ (1 - p) * (η ^ p * (L / 4)) = 5 / 4 * (η * L) := by
            linear_combination (L / 4) * h4
          rw [this, h5]
          have : 0 < ρ * ‖φ0‖ := by positivity
          linarith
  have hint : IntegrableOn (fun s => φ s - φ0) (Ioc 0 L) :=
    ⟨by fun_prop, hI.trans_lt ENNReal.ofReal_lt_top⟩
  have hint' : IntegrableOn φ (Ioc 0 L) := by
    have : IntegrableOn (fun s => (φ s - φ0) + φ0) (Ioc 0 L) :=
      hint.add (integrableOn_const (by simp))
    simpa using this
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)), ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioi_self : Ioc (0:ℝ) L ⊆ Ioi 0) hU
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with s hs hsL
    have hsub : Ioc 0 s ⊆ Ioc 0 L := Ioc_subset_Ioc_right hsL.2
    have h2 : U s - u0 - s * φ0 = ∫ r in Ioc 0 s, (φ r - φ0) := by
      rw [integral_sub (hint'.mono_set hsub) (integrableOn_const (by simp)), hs]
      simp [hsL.1.le]
    rw [h2]
    have h3 : ‖∫ r in Ioc 0 s, (φ r - φ0)‖ₑ ≤ ENNReal.ofReal (ρ * ‖φ0‖ / 2) :=
      (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_set hsub).trans hI)
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [← hL, ← hη]
  set S := {s : ℝ | s ∈ Ioc (L / 2) L ∧ ‖φ s - φ0‖ ≤ η ∧ ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2}
  have hcov : volume (Ioc (L / 2) L) ≤ volume S +
      (volume.restrict (Ioc 0 L) {s | ENNReal.ofReal (η ^ p) ≤ ‖φ s - φ0‖ₑ ^ p} +
        volume.restrict (Ioc 0 L) {s | ¬ ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2}) := by
    have hsub : Ioc (L / 2) L ⊆ Ioc 0 L := Ioc_subset_Ioc_left (by linarith)
    calc volume (Ioc (L / 2) L) = volume.restrict (Ioc 0 L) (Ioc (L / 2) L) := by
          rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub]
      _ ≤ volume.restrict (Ioc 0 L) (S ∪ ({s | ENNReal.ofReal (η ^ p) ≤ ‖φ s - φ0‖ₑ ^ p} ∪
            {s | ¬ ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2})) := by
          refine measure_mono fun s hs => ?_
          by_cases h1 : ‖U s - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2
          · by_cases h2 : ‖φ s - φ0‖ ≤ η
            · exact Or.inl ⟨hs, h2, h1⟩
            · refine Or.inr (Or.inl ?_)
              simp only [mem_ofPred_eq]
              rw [← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
              apply ENNReal.ofReal_le_ofReal
              exact Real.rpow_le_rpow hη0.le (not_le.1 h2).le (by linarith)
          · exact Or.inr (Or.inr h1)
      _ ≤ _ := (measure_union_le _ _).trans
          (add_le_add (Measure.restrict_apply_le _ _) (measure_union_le _ _))
  rw [ae_iff.1 hae, add_zero, Real.volume_Ioc] at hcov
  have h6 := hcov.trans (add_le_add_right hCh _)
  have h7 : ENNReal.ofReal (L - L / 2) = ENNReal.ofReal (L / 4) + ENNReal.ofReal (L / 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [h7] at h6
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h6

/-- pointwise comparison -/
lemma point_cmp {p T M ρ δ s : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) (hT1 : T < 1) (hM : 12 ≤ M)
    (hδ : 0 < δ) (hρ : δ ≤ ρ) {φ0 u0 φ1 u1 : ℂ} (h0 : φ0 ≠ 0) (hu0 : ‖u0‖ ≤ ρ * ‖φ0‖)
    (hs : s ∈ Ioc (M * ρ / 2) (M * ρ)) (h1 : ‖φ1 - φ0‖ ≤ 1 / (4 * M) * ‖φ0‖)
    (h2 : ‖u1 - u0 - s * φ0‖ ≤ ρ * ‖φ0‖ / 2) :
    |s - max (‖u1‖ / ‖φ1‖) δ| ≤ 12 * max (‖u1‖ / ‖φ1‖) δ / M ∧
    ‖φ0‖ ^ p * ρ ^ (-T) / (M * ρ) ≤ (2 : ℝ) ^ p * 3 * M ^ T *
      (‖φ1‖ ^ p * (max (‖u1‖ / ‖φ1‖) δ) ^ (-T) / max (‖u1‖ / ‖φ1‖) δ) := by
  have hn : 0 < ‖φ0‖ := norm_pos_iff.2 h0
  have hM0 : 0 < M := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  have hε : 1 / (4 * M) * ‖φ0‖ ≤ ‖φ0‖ / 4 := by
    have : 1 / (4 * M) ≤ 1 / 4 := by apply one_div_le_one_div_of_le <;> linarith
    calc _ ≤ 1 / 4 * ‖φ0‖ := by gcongr
      _ = _ := by ring
  have h3 : 3 / 4 * ‖φ0‖ ≤ ‖φ1‖ := by
    have : ‖φ0‖ ≤ ‖φ1‖ + ‖φ1 - φ0‖ := by
      have := norm_sub_le φ1 (φ1 - φ0); simpa using this
    linarith
  have hn1 : 0 < ‖φ1‖ := by linarith
  have hsφ : ‖(s : ℂ) * φ1‖ = s * ‖φ1‖ := by simp [abs_of_pos hs0]
  have h4 : ‖u1 - s * φ1‖ ≤ 7 / 4 * (ρ * ‖φ0‖) := by
    have e : u1 - s * φ1 = (u1 - u0 - s * φ0) + u0 - s * (φ1 - φ0) := by ring
    have e2 : ‖(s : ℂ) * (φ1 - φ0)‖ ≤ ρ * ‖φ0‖ / 4 := by
      rw [norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      calc s * ‖φ1 - φ0‖ ≤ (M * ρ) * (1 / (4 * M) * ‖φ0‖) := by
            gcongr; exact hs.2
        _ = _ := by field_simp
    rw [e]
    have := norm_sub_le ((u1 - u0 - s * φ0) + u0) (s * (φ1 - φ0))
    have := norm_add_le (u1 - u0 - s * φ0) u0
    linarith
  have h5 : ‖u1 - s * φ1‖ ≤ 3 * ρ * ‖φ1‖ := by nlinarith
  have h6 : |‖u1‖ - s * ‖φ1‖| ≤ 3 * ρ * ‖φ1‖ := by
    rw [← hsφ]; exact (abs_norm_sub_norm_le _ _).trans h5
  obtain ⟨r, hr⟩ : ∃ r, r = ‖u1‖ / ‖φ1‖ := ⟨_, rfl⟩
  have hu1 : ‖u1‖ = r * ‖φ1‖ := by rw [hr]; field_simp
  have h7 : |r - s| ≤ 3 * ρ := by
    rw [hu1, ← sub_mul, abs_mul, abs_of_pos hn1] at h6
    exact le_of_mul_le_mul_right h6 hn1
  obtain ⟨h8, h9⟩ := abs_le.1 h7
  have h10 : 12 * ρ ≤ M * ρ := by gcongr
  have h11 : M * ρ / 4 ≤ r := by linarith [hs.1]
  have h12 : r ≤ 3 / 2 * (M * ρ) := by linarith [hs.2]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h11
  have hmax : max (‖u1‖ / ‖φ1‖) δ = r := by rw [← hr]; apply max_eq_left; linarith
  rw [hmax]
  constructor
  · rw [abs_sub_comm]
    refine h7.trans ?_
    rw [le_div_iff₀ hM0]; linarith
  · have a1 : ‖φ0‖ ^ p ≤ 2 ^ p * ‖φ1‖ ^ p := by
      rw [← Real.mul_rpow (by norm_num) hn1.le]
      exact Real.rpow_le_rpow hn.le (by linarith) (by linarith)
    have a2 : ρ ^ (-T) ≤ 2 * M ^ T * r ^ (-T) := by
      have b1 : (3 / 2 * (M * ρ)) ^ (-T) ≤ r ^ (-T) :=
        Real.rpow_le_rpow_of_nonpos hr0 h12 (by linarith)
      have b2 : (3 / 2 * (M * ρ)) ^ (-T) = (3 / 2 : ℝ) ^ (-T) * M ^ (-T) * ρ ^ (-T) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hM0.le hρ0.le]; ring
      have b3 : 1 ≤ 2 * (3 / 2 : ℝ) ^ (-T) := by
        rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, one_le_div (by positivity)]
        calc (3 / 2 : ℝ) ^ T ≤ (3 / 2) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hT1.le
          _ ≤ 2 := by norm_num
      have b4 : M ^ T * M ^ (-T) = 1 := by rw [← Real.rpow_add hM0]; simp
      calc ρ ^ (-T) = 1 * ρ ^ (-T) := (one_mul _).symm
        _ ≤ (2 * (3 / 2 : ℝ) ^ (-T)) * ρ ^ (-T) := by gcongr
        _ = 2 * M ^ T * ((3 / 2 : ℝ) ^ (-T) * M ^ (-T) * ρ ^ (-T)) := by
            linear_combination (-(2 * (3 / 2 : ℝ) ^ (-T)) * ρ ^ (-T)) * b4
        _ ≤ _ := by rw [← b2]; gcongr
    have a3 : 1 / (M * ρ) ≤ 3 / 2 * (1 / r) := by
      rw [div_le_iff₀ (by positivity)]
      have : 3 / 2 * (1 / r) * (M * ρ) = (3 / 2 * (M * ρ)) / r := by ring
      rw [this, one_le_div hr0]; exact h12
    calc ‖φ0‖ ^ p * ρ ^ (-T) / (M * ρ) = ‖φ0‖ ^ p * ρ ^ (-T) * (1 / (M * ρ)) := by ring
      _ ≤ (2 ^ p * ‖φ1‖ ^ p) * (2 * M ^ T * r ^ (-T)) * (3 / 2 * (1 / r)) := by gcongr
      _ = _ := by ring

lemma hardy_M {p T : ℝ} (hT1 : T < 1) :
    ∃ M : ℝ, 12 ≤ M ∧ 4 * (2 ^ p * 3 * M ^ T) * (24 / M) ≤ 1 / 2 := by
  have hb : (0:ℝ) < 576 * 2 ^ p := by positivity
  set M0 : ℝ := (576 * 2 ^ p) ^ (1 / (1 - T))
  refine ⟨max 12 M0, le_max_left _ _, ?_⟩
  set M := max 12 M0
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h1 : 576 * 2 ^ p ≤ M ^ (1 - T) := by
    calc 576 * 2 ^ p = M0 ^ (1 - T) := by
          rw [← Real.rpow_mul hb.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ M ^ (1 - T) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
  have h2 : M ^ (1 - T) * M ^ T = M := by rw [← Real.rpow_add hM0]; simp
  have h3 : 0 < M ^ T := by positivity
  have h4 : 576 * 2 ^ p * M ^ T ≤ M := by
    calc _ ≤ M ^ (1 - T) * M ^ T := by gcongr
      _ = M := h2
  rw [mul_div_assoc', div_le_iff₀ hM0]
  linarith

/-- Hardy type inequality, truncated at `δ`, with a constant independent of `δ`. -/
lemma hardy_trunc {p T : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (d : ℕ) (e : E d) (u f : E d → ℂ) (δ : ℝ), 0 < δ →
      Measurable u → Measurable f → ∫⁻ x, ‖f x‖ₑ ^ p ≠ ⊤ →
      (∀ᵐ x : E d, ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        u (x + s • e) - u x = ∫ r in Ioc 0 s, f (x + r • e)) →
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p * (max (‖u x‖ / ‖f x‖) δ) ^ (-T)) ≤
        C * ∫⁻ x, ∫⁻ s in Ioi (0:ℝ), ‖f (x + s • e) - f x‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T)) := by
  obtain ⟨M, hM, hMc⟩ := hardy_M (p := p) hT1
  have hM0 : 0 < M := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 / (4 * M)) ^ p * M ^ (-T) / 4 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨2 * ENNReal.ofReal κ⁻¹, by finiteness, ?_⟩
  intro d e u f δ hδ hu hf hfin hline
  set ρ : E d → ℝ := fun x => max (‖u x‖ / ‖f x‖) δ with hρdef
  have hρm : Measurable ρ := by fun_prop
  have hρ0 : ∀ x, 0 < ρ x := fun x => lt_of_lt_of_le hδ (le_max_right _ _)
  set F : E d → ℝ := fun x => ‖f x‖ ^ p * ρ x ^ (-T) with hFdef
  have hFm : Measurable F := by fun_prop
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    have := hρ0 x
    simp only [hFdef]; positivity
  set A : E d → ℝ≥0∞ := fun x =>
    ∫⁻ s in Ioi (0:ℝ), ‖f (x + s • e) - f x‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T)) with hAdef
  have hAm : Measurable A := by
    simp only [hAdef]
    apply Measurable.lintegral_prod_right'
      (f := fun z : E d × ℝ => ‖f (z.1 + z.2 • e) - f z.1‖ₑ ^ p * ENNReal.ofReal (z.2 ^ (-1 - T)))
    fun_prop
  set S : Set (E d × ℝ) := {z | |z.2 - ρ z.1| ≤ 12 * ρ z.1 / M} with hSdef
  have hSm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  set H : E d × ℝ → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal (F z.1 / ρ z.1)) with hHdef
  have hHm : Measurable H := Measurable.indicator (by fun_prop) hSm
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ p * 3 * M ^ T := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  -- pointwise bound
  have hpt : ∀ᵐ x : E d, ENNReal.ofReal (F x) ≤ ENNReal.ofReal κ⁻¹ * A x +
      ENNReal.ofReal (4 * c) * ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s) := by
    filter_upwards [hline] with x hx
    by_cases h0 : f x = 0
    · have : F x = 0 := by simp [hFdef, h0, Real.zero_rpow (by linarith : p ≠ 0)]
      simp [this]
    by_cases hAx : A x ≤ ENNReal.ofReal (κ * F x)
    · refine le_trans ?_ le_add_self
      have hu0 : ‖u x‖ ≤ ρ x * ‖f x‖ := by
        have : 0 < ‖f x‖ := norm_pos_iff.2 h0
        rw [← div_le_iff₀ this]; exact le_max_left _ _
      have hgood := line_good (p := p) (T := T) (M := M) (ρ := ρ x) hp hT0 (by linarith) (hρ0 x)
        (φ := fun s => f (x + s • e)) (U := fun s => u (x + s • e)) (φ0 := f x) (u0 := u x)
        (by fun_prop) h0 hx (by rw [← hκ]; exact hAx)
      set v := F x / (M * ρ x) / c
      have hv0 : 0 ≤ v := by have := hF0 x; have := hρ0 x; positivity
      have hcheb := mul_meas_ge_le_lintegral₀ (μ := volume.restrict (Ioi (0:ℝ)))
        (f := fun s => H (x + s • e, s)) (by fun_prop) (ENNReal.ofReal v)
      have hsub : {s : ℝ | s ∈ Ioc (M * ρ x / 2) (M * ρ x) ∧
          ‖f (x + s • e) - f x‖ ≤ 1 / (4 * M) * ‖f x‖ ∧
          ‖u (x + s • e) - u x - s * f x‖ ≤ ρ x * ‖f x‖ / 2} ⊆
          {s | ENNReal.ofReal v ≤ H (x + s • e, s)} ∩ Ioi 0 := by
        rintro s ⟨hs, h1, h2⟩
        obtain ⟨k1, k2⟩ := point_cmp hp hT0 hT1 hM hδ (le_max_right _ _) h0 hu0 hs h1 h2
        have hs0 : 0 < s := lt_trans (by have := hρ0 x; positivity) hs.1
        refine ⟨?_, hs0⟩
        have hmem : (x + s • e, s) ∈ S := k1
        simp only [mem_ofPred_eq, hHdef, indicator_of_mem hmem]
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hc0, mul_comm _ c, hc]
        exact k2
      have h3 : ENNReal.ofReal (M * ρ x / 4) ≤
          (volume.restrict (Ioi (0:ℝ))) {s | ENNReal.ofReal v ≤ H (x + s • e, s)} := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact hgood.trans (measure_mono hsub)
      calc ENNReal.ofReal (F x)
          = ENNReal.ofReal (4 * c) * (ENNReal.ofReal v * ENNReal.ofReal (M * ρ x / 4)) := by
            have := hρ0 x
            rw [← ENNReal.ofReal_mul hv0, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [v]; field_simp
        _ ≤ _ := by
            gcongr
            refine le_trans ?_ hcheb
            gcongr
    · refine le_trans ?_ le_self_add
      have h1 := (not_le.1 hAx).le
      calc ENNReal.ofReal (F x) = ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (κ * F x) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
        _ ≤ _ := by gcongr
  -- integrate
  have hswap : ∫⁻ x : E d, ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s) ≤
      ENNReal.ofReal (24 / M) * ∫⁻ x, ENNReal.ofReal (F x) := by
    calc ∫⁻ x : E d, ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s)
        = ∫⁻ s in Ioi (0:ℝ), ∫⁻ x : E d, H (x + s • e, s) :=
          lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ s in Ioi (0:ℝ), ∫⁻ x : E d, H (x, s) := by
          refine lintegral_congr fun s => ?_
          exact lintegral_add_right_eq_self (fun x => H (x, s)) (s • e)
      _ = ∫⁻ x : E d, ∫⁻ s in Ioi (0:ℝ), H (x, s) :=
          (lintegral_lintegral_swap (f := fun x s => H (x, s)) (by fun_prop)).symm
      _ ≤ ∫⁻ x : E d, ENNReal.ofReal (24 / M) * ENNReal.ofReal (F x) := by
          refine lintegral_mono fun x => ?_
          have hr := hρ0 x
          calc ∫⁻ s in Ioi (0:ℝ), H (x, s) ≤ ∫⁻ s, H (x, s) := setLIntegral_le_lintegral _ _
            _ ≤ ∫⁻ s, (Icc (ρ x - 12 * ρ x / M) (ρ x + 12 * ρ x / M)).indicator
                  (fun _ => ENNReal.ofReal (F x / ρ x)) s := by
                refine lintegral_mono fun s => ?_
                by_cases hm : (x, s) ∈ S
                · have h2 : s ∈ Icc (ρ x - 12 * ρ x / M) (ρ x + 12 * ρ x / M) := by
                    obtain ⟨h3, h4⟩ := abs_le.1 (show |s - ρ x| ≤ 12 * ρ x / M from hm)
                    constructor <;> linarith
                  simp only [hHdef]
                  rw [indicator_of_mem hm, indicator_of_mem h2]
                · simp only [hHdef]
                  rw [indicator_of_notMem hm]; exact bot_le
            _ = ENNReal.ofReal (F x / ρ x) * ENNReal.ofReal (24 * ρ x / M) := by
                rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
                congr 2; ring
            _ = _ := by
                have := hF0 x
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp
      _ = _ := lintegral_const_mul _ (by fun_prop)
  set X := ∫⁻ x, ENNReal.ofReal (F x) with hX
  have hXfin : X ≠ ⊤ := by
    have : X ≤ ENNReal.ofReal (δ ^ (-T)) * ∫⁻ x, ‖f x‖ₑ ^ p := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun x => ?_
      simp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      simp only [hFdef]
      have h9 : ρ x ^ (-T) ≤ δ ^ (-T) :=
        Real.rpow_le_rpow_of_nonpos hδ (le_max_right _ _) (by linarith)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h9 (by positivity)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) this
  have hmain : X ≤ ENNReal.ofReal κ⁻¹ * (∫⁻ x, A x) + X / 2 := by
    calc X ≤ ∫⁻ x, (ENNReal.ofReal κ⁻¹ * A x +
          ENNReal.ofReal (4 * c) * ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal κ⁻¹ * (∫⁻ x, A x) +
          ENNReal.ofReal (4 * c) * ∫⁻ x, ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s) := by
          have hm2 : Measurable fun x : E d => ∫⁻ s in Ioi (0:ℝ), H (x + s • e, s) :=
            Measurable.lintegral_prod_right' (f := fun z : E d × ℝ => H (z.1 + z.2 • e, z.2))
              (by fun_prop)
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hAm,
            lintegral_const_mul _ hm2]
      _ ≤ ENNReal.ofReal κ⁻¹ * (∫⁻ x, A x) + ENNReal.ofReal (4 * c) *
          (ENNReal.ofReal (24 / M) * X) := by gcongr
      _ ≤ _ := by
          gcongr
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ENNReal.div_eq_inv_mul]
          gcongr
          rw [hc]
          refine (ENNReal.ofReal_le_ofReal hMc).trans ?_
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have h2 : X / 2 ≤ ENNReal.ofReal κ⁻¹ * ∫⁻ x, A x := by
    have h3 : X / 2 + X / 2 ≤ ENNReal.ofReal κ⁻¹ * (∫⁻ x, A x) + X / 2 := by
      rw [ENNReal.add_halves]; exact hmain
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hXfin (by norm_num))).1 h3
  calc X = 2 * (X / 2) := by
        rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ 2 * (ENNReal.ofReal κ⁻¹ * ∫⁻ x, A x) := by gcongr
    _ = _ := by ring

/-- `L^p` modulus of continuity. -/
noncomputable def Phi {d : ℕ} (p : ℝ) (g : E d → ℂ) (h : E d) : ℝ≥0∞ :=
  ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p

/-- The kernel `|h|^{-(d+T)}`. -/
noncomputable def Ker (d : ℕ) (T : ℝ) (h : E d) : ℝ≥0∞ := ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)))

@[fun_prop]
lemma Ker_meas (d : ℕ) (T : ℝ) : Measurable (Ker d T) := by unfold Ker; fun_prop

@[fun_prop]
lemma Phi_meas {d : ℕ} (p : ℝ) {g : E d → ℂ} (hg : Measurable g) : Measurable (Phi p g) := by
  unfold Phi
  exact Measurable.lintegral_prod_right' (f := fun z : E d × E d => ‖g (z.2 + z.1) - g z.2‖ₑ ^ p)
    (by fun_prop)

lemma lint_smul {d : ℕ} {f : E d → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f (r • x) = ENNReal.ofReal ((r ^ d)⁻¹) * ∫⁻ x, f x := by
  have h1 : ∫⁻ x, f (r • x) = ∫⁻ y, f y ∂(Measure.map (fun x : E d => r • x) volume) := by
    rw [lintegral_map hf (by fun_prop)]
  rw [h1, Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure]
  simp [abs_of_pos hr]

lemma ker_const {d : ℕ} (hd : 1 ≤ d) {p T : ℝ} (hT0 : 0 < T) (hTp : T < p) :
    ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 ‖h‖) ^ p) ≠ ⊤ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hI : Integrable (fun h : E d => (fun y : ℝ => y ^ (-((d:ℝ) + T)) * (min 1 y) ^ p) ‖h‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (E d))
      (f := fun y : ℝ => y ^ (-((d:ℝ) + T)) * (min 1 y) ^ p)).2 ?_
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    have e : ∀ y ∈ Ioi (0:ℝ), y ^ (d - 1) * (y ^ (-((d:ℝ) + T)) * (min 1 y) ^ p) =
        y ^ (-1 - T) * (min 1 y) ^ p := by
      intro y hy
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hy]
      congr 2
      push_cast [Nat.cast_sub hd]; ring
    rw [integrableOn_congr_fun e measurableSet_Ioi, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun y : ℝ => y ^ (p - 1 - T)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1
      refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioc
      simp only
      rw [min_eq_right hy.2, ← Real.rpow_add hy.1]; congr 1; ring
    · have h1 : IntegrableOn (fun y : ℝ => y ^ (-1 - T)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
      simp only
      rw [min_eq_left (le_of_lt hy)]; simp
  have h2 := hI.lintegral_lt_top
  exact h2.ne

lemma ker_scale {d : ℕ} {p T : ℝ} {R : ℝ} (hR : 0 < R) :
    ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 (‖h‖ / R)) ^ p) =
    ENNReal.ofReal (R ^ (-T)) *
      ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 ‖h‖) ^ p) := by
  have h1 := lint_smul (d := d)
    (f := fun h => ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 ‖h‖) ^ p)) (by fun_prop)
    (inv_pos.2 hR)
  have h2 : ∀ h : E d, ENNReal.ofReal (‖R⁻¹ • h‖ ^ (-((d:ℝ) + T)) * (min 1 ‖R⁻¹ • h‖) ^ p) =
      ENNReal.ofReal (R ^ ((d:ℝ) + T)) *
        ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 (‖h‖ / R)) ^ p) := by
    intro h
    have hn : ‖R⁻¹ • h‖ = ‖h‖ / R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    rw [← ENNReal.ofReal_mul (by positivity), hn, div_eq_mul_inv,
      Real.mul_rpow (norm_nonneg _) (by positivity), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      neg_neg]
    congr 1; ring
  simp_rw [h2] at h1
  rw [lintegral_const_mul _ (by fun_prop)] at h1
  have h3 : ENNReal.ofReal (R ^ (-((d:ℝ) + T))) * ENNReal.ofReal (R ^ ((d:ℝ) + T)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hR]; simp
  have h4 : ENNReal.ofReal (R ^ (-((d:ℝ) + T))) * ENNReal.ofReal (((R⁻¹ ^ d))⁻¹) =
      ENNReal.ofReal (R ^ (-T)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_add hR]; congr 1; ring
  calc _ = (ENNReal.ofReal (R ^ (-((d:ℝ) + T))) * ENNReal.ofReal (R ^ ((d:ℝ) + T))) *
        ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 (‖h‖ / R)) ^ p) := by
        rw [h3, one_mul]
    _ = _ := by rw [mul_assoc, h1, ← mul_assoc, h4]

lemma Phi_sub {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {g : E d → ℂ} (hg : Measurable g) (v w : E d) :
    Phi p g v ≤ 2 ^ (p - 1) * (Phi p g w + Phi p g (v - w)) := by
  have h1 : Phi p g (v - w) = ∫⁻ x, ‖g (x + v) - g (x + w)‖ₑ ^ p := by
    unfold Phi
    rw [← lintegral_add_right_eq_self (fun x => ‖g (x + (v - w)) - g x‖ₑ ^ p) w]
    refine lintegral_congr fun x => ?_
    congr 4; abel_nf
  rw [h1]
  unfold Phi
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  gcongr
  calc ‖g (x + v) - g x‖ₑ = ‖(g (x + w) - g x) + (g (x + v) - g (x + w))‖ₑ := by congr 1; ring
    _ ≤ _ := eNorm_add_le _ _

lemma slice {d : ℕ} (hd : 1 ≤ d) {p T : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (e : E d) (g : E d → ℂ), ‖e‖ = 1 → Measurable g →
      ∫⁻ x, ∫⁻ s in Ioi (0:ℝ), ‖g (x + s • e) - g x‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T)) ≤
        C * ∫⁻ h, Phi p g h * Ker d T h := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨V, hV⟩ : ∃ V, V = volume (Metric.ball (0 : E d) 1) := ⟨_, rfl⟩
  have hV0 : V ≠ 0 := by rw [hV]; exact (Metric.measure_ball_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := by rw [hV]; exact measure_ball_lt_top.ne
  have hdT : 0 < (d:ℝ) + T := by positivity
  refine ⟨2 ^ p * V⁻¹ * ENNReal.ofReal (2 ^ ((d:ℝ) + T) / (d + T)), ?_, ?_⟩
  · have : V⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hV0
    finiteness
  intro e g he hg
  have hΦ := Phi_meas p hg
  -- estimate at a fixed `s`
  have key : ∀ s ∈ Ioi (0:ℝ), Phi p g (s • e) * ENNReal.ofReal (s ^ (-1 - T)) ≤
      2 ^ p * V⁻¹ * ∫⁻ w : E d, {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s) := by
    intro s hs
    have hs : 0 < s := hs
    have e1 : ∫⁻ w : E d, {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s) =
        (∫⁻ w in Metric.ball (0 : E d) (2 * s), Phi p g w) *
          ENNReal.ofReal (s ^ (-1 - T - d)) := by
      rw [← lintegral_mul_const _ hΦ, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_congr fun w => ?_
      simp only [indicator, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have e2 : volume (Metric.ball (0 : E d) s) * Phi p g (s • e) ≤
        2 ^ p * ∫⁻ w in Metric.ball (0 : E d) (2 * s), Phi p g w := by
      calc volume (Metric.ball (0 : E d) s) * Phi p g (s • e)
          = ∫⁻ w in Metric.ball (0 : E d) s, Phi p g (s • e) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ w in Metric.ball (0 : E d) s, 2 ^ (p - 1) * (Phi p g w + Phi p g (s • e - w)) :=
            lintegral_mono fun w => Phi_sub hp hg _ _
        _ = 2 ^ (p - 1) * ((∫⁻ w in Metric.ball (0 : E d) s, Phi p g w) +
              ∫⁻ w in Metric.ball (0 : E d) s, Phi p g (s • e - w)) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hΦ]
        _ ≤ 2 ^ (p - 1) * ((∫⁻ w in Metric.ball (0 : E d) (2 * s), Phi p g w) +
              ∫⁻ w in Metric.ball (0 : E d) (2 * s), Phi p g w) := by
            gcongr 2 ^ (p - 1) * (?_ + ?_)
            · exact lintegral_mono_set (Metric.ball_subset_ball (by linarith))
            · rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← lintegral_sub_left_eq_self _ (s • e)]
              refine lintegral_mono fun w => ?_
              by_cases hw : s • e - w ∈ Metric.ball (0 : E d) s
              · have hw2 : w ∈ Metric.ball (0 : E d) (2 * s) := by
                  simp only [Metric.mem_ball, dist_zero_right] at hw ⊢
                  have h1 := norm_sub_le (s • e) (s • e - w)
                  have h2 : ‖s • e‖ = s := by rw [norm_smul, he, Real.norm_of_nonneg hs.le, mul_one]
                  have h3 : s • e - (s • e - w) = w := by abel
                  rw [h3, h2] at h1; linarith
                simp only [indicator_of_mem hw, indicator_of_mem hw2]
                have h3 : s • e - (s • e - w) = w := by abel
                rw [h3]
              · simp only [indicator_of_notMem hw]; exact bot_le
        _ = _ := by
            rw [← two_mul, ← mul_assoc]
            congr 1
            nth_rewrite 2 [← ENNReal.rpow_one 2]
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]; simp
    have e3 : volume (Metric.ball (0 : E d) s) = ENNReal.ofReal (s ^ (d:ℝ)) * V := by
      rw [Measure.addHaar_ball_of_pos _ _ hs, hV]; simp
    have e4 : ENNReal.ofReal (s ^ (d:ℝ)) * ENNReal.ofReal (s ^ (-1 - T - d)) =
        ENNReal.ofReal (s ^ (-1 - T)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs]; congr 2; ring
    rw [e1, ← e4]
    calc Phi p g (s • e) * (ENNReal.ofReal (s ^ (d:ℝ)) * ENNReal.ofReal (s ^ (-1 - T - d)))
        = V⁻¹ * V * (Phi p g (s • e) *
          (ENNReal.ofReal (s ^ (d:ℝ)) * ENNReal.ofReal (s ^ (-1 - T - d)))) := by
          rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      _ = V⁻¹ * (volume (Metric.ball (0 : E d) s) * Phi p g (s • e)) *
          ENNReal.ofReal (s ^ (-1 - T - d)) := by rw [e3]; ring
      _ ≤ V⁻¹ * (2 ^ p * ∫⁻ w in Metric.ball (0 : E d) (2 * s), Phi p g w) *
          ENNReal.ofReal (s ^ (-1 - T - d)) := by gcongr
      _ = _ := by ring
  have hSm : MeasurableSet {z : E d × ℝ | ‖z.1‖ < 2 * z.2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hJm : Measurable ({z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d)))) :=
    Measurable.indicator (by fun_prop) hSm
  calc ∫⁻ x, ∫⁻ s in Ioi (0:ℝ), ‖g (x + s • e) - g x‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T))
      = ∫⁻ s in Ioi (0:ℝ), ∫⁻ x, ‖g (x + s • e) - g x‖ₑ ^ p * ENNReal.ofReal (s ^ (-1 - T)) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ s in Ioi (0:ℝ), Phi p g (s • e) * ENNReal.ofReal (s ^ (-1 - T)) := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_mul_const _ (by fun_prop)]; rfl
    _ ≤ ∫⁻ s in Ioi (0:ℝ), 2 ^ p * V⁻¹ * ∫⁻ w : E d, {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s) :=
        setLIntegral_mono' measurableSet_Ioi key
    _ = 2 ^ p * V⁻¹ * ∫⁻ s in Ioi (0:ℝ), ∫⁻ w : E d, {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s) := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_left' hJm
    _ = 2 ^ p * V⁻¹ * ∫⁻ w : E d, ∫⁻ s in Ioi (0:ℝ), {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
        (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s) := by
        congr 1
        exact (lintegral_lintegral_swap (f := fun w s => {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
          (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s))
          hJm.aemeasurable).symm
    _ ≤ 2 ^ p * V⁻¹ * ∫⁻ w : E d, ENNReal.ofReal (2 ^ ((d:ℝ) + T) / (d + T)) *
          (Phi p g w * Ker d T w) := by
        gcongr 2 ^ p * V⁻¹ * ?_
        refine lintegral_mono_ae ?_
        have hne : ∀ᵐ w : E d, w ≠ 0 := by
          simp [ae_iff, measure_singleton]
        filter_upwards [hne] with w hw
        have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
        have hw2 : 0 < ‖w‖ / 2 := by positivity
        calc ∫⁻ s in Ioi (0:ℝ), {z : E d × ℝ | ‖z.1‖ < 2 * z.2}.indicator
              (fun z => Phi p g z.1 * ENNReal.ofReal (z.2 ^ (-1 - T - d))) (w, s)
            ≤ ∫⁻ s : ℝ, (Ioi (‖w‖ / 2)).indicator
                (fun s => Phi p g w * ENNReal.ofReal (s ^ (-1 - T - d))) s := by
              refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => ?_)
              simp only [indicator, mem_ofPred_eq, mem_Ioi]
              by_cases h : ‖w‖ < 2 * s
              · rw [ite_eq_left h, ite_eq_left (by linarith)]
              · rw [ite_eq_right h]; exact bot_le
          _ = Phi p g w * ∫⁻ s in Ioi (‖w‖ / 2), ENNReal.ofReal (s ^ (-1 - T - d)) := by
              rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop)]
          _ = Phi p g w * ENNReal.ofReal (2 ^ ((d:ℝ) + T) / (d + T) * ‖w‖ ^ (-((d:ℝ) + T))) := by
              congr 1
              rw [← ofReal_integral_eq_lintegral_ofReal
                (integrableOn_Ioi_rpow_of_lt (by linarith) hw2)
                ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
                  Real.rpow_nonneg (hw2.le.trans (le_of_lt hs)) _),
                integral_Ioi_rpow_of_lt (by linarith) hw2]
              congr 1
              have h5 : -1 - T - (d:ℝ) + 1 = -((d:ℝ) + T) := by ring
              rw [h5, Real.div_rpow hw0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
              field_simp
          _ = _ := by
              rw [ENNReal.ofReal_mul (by positivity)]; unfold Ker; ring
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc]

lemma int_shear {d : ℕ} {D : E d → ℂ} (hD : Measurable D) (hDl : LocallyIntegrable D) (v : E d)
    (R : ℝ) : Integrable (fun z : E d × ℝ => D (z.1 + z.2 • v))
      ((volume.restrict (Metric.closedBall 0 R)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ x in Metric.closedBall 0 (R + ‖v‖), ‖D x‖ₑ < ⊤ :=
    (hDl.integrableOn_isCompact (isCompact_closedBall _ _)).2
  unfold HasFiniteIntegral
  rw [lintegral_prod_symm _ (by fun_prop)]
  calc ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ x in Metric.closedBall 0 R, ‖D (x + r • v)‖ₑ
      ≤ ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ x in Metric.closedBall 0 (R + ‖v‖), ‖D x‖ₑ := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
          ← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
          ← lintegral_add_right_eq_self
            ((Metric.closedBall (0 : E d) (R + ‖v‖)).indicator fun x => ‖D x‖ₑ) (r • v)]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E d) R
        · have hx2 : x + r • v ∈ Metric.closedBall (0 : E d) (R + ‖v‖) := by
            simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
            refine (norm_add_le _ _).trans (add_le_add hx ?_)
            rw [norm_smul, Real.norm_of_nonneg hr.1.le]
            exact mul_le_of_le_one_left (norm_nonneg _) hr.2
          simp only [indicator_of_mem hx, indicator_of_mem hx2]; exact le_rfl
        · simp only [indicator_of_notMem hx]; exact bot_le
    _ < ⊤ := by simp [h1]

lemma int_test {d : ℕ} {u : E d → ℂ} (hu : Measurable u) (hul : LocallyIntegrable u) (v : E d)
    {φ : E d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z : E d × ℝ => ((φ (z.1 - z.2 • v) : ℝ) : ℂ) * u z.1)
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  have h1 : Integrable ((Metric.closedBall (0 : E d) (R + ‖v‖)).indicator fun x => C * ‖u x‖) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact ((hul.integrableOn_isCompact (isCompact_closedBall _ _)).norm).const_mul C
  have h2 := h1.comp_fst (volume.restrict (Ioc (0:ℝ) 1))
  have hm : Measurable φ := hφ.measurable
  refine h2.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  have h3 : ∀ᵐ z : E d × ℝ ∂(volume.prod (volume.restrict (Ioc (0:ℝ) 1))), z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h3] with z hz
  by_cases hx : z.1 ∈ Metric.closedBall (0 : E d) (R + ‖v‖)
  · rw [indicator_of_mem hx, norm_mul, Complex.norm_real]
    gcongr
    exact hC _
  · rw [indicator_of_notMem hx]
    have : φ (z.1 - z.2 • v) = 0 := by
      by_contra h
      apply hx
      have h4 := hR (subset_tsupport _ h)
      simp only [Metric.mem_closedBall, dist_zero_right] at h4 ⊢
      have h5 : z.1 = (z.1 - z.2 • v) + z.2 • v := by abel
      rw [h5]
      refine (norm_add_le _ _).trans (add_le_add h4 ?_)
      rw [norm_smul, Real.norm_of_nonneg hz.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hz.2
    simp [this]

lemma transl {d : ℕ} {u D : E d → ℂ} (hu : Measurable u) (hul : LocallyIntegrable u)
    (hD : Measurable D) (hDl : LocallyIntegrable D) (v : E d)
    (H : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * u x = - ∫ x, ((φ x : ℝ) : ℂ) * D x) :
    ∀ᵐ x, u (x + v) - u x = ∫ r in Ioc (0:ℝ) 1, D (x + r • v) := by
  have hW : LocallyIntegrable fun x => ∫ r in Ioc (0:ℝ) 1, D (x + r • v) := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact IntegrableOn.mono_set (int_shear hD hDl v R).integral_prod_left hR
  have huv : LocallyIntegrable fun x => u (x + v) := by
    rw [locallyIntegrable_iff]
    intro K hK
    have h1 : IntegrableOn u ((Homeomorph.addRight v) '' K) :=
      hul.integrableOn_isCompact (hK.image (Homeomorph.addRight v).continuous)
    have h2 := (measurePreserving_add_right (volume : Measure (E d)) v).integrableOn_comp_preimage
      (Homeomorph.addRight v).measurableEmbedding (f := u) (s := (Homeomorph.addRight v) '' K)
    have h3 : (fun x => x + v) ⁻¹' ((Homeomorph.addRight v) '' K) = K :=
      preimage_image_eq _ (Homeomorph.addRight v).injective
    rw [h3] at h2
    exact h2.2 h1
  refine ae_eq_of_integral_contDiff_smul_eq (huv.sub hul) hW ?_
  intro φ hφ hφc
  have i1 : Integrable fun x => φ x • u (x + v) :=
    huv.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have i2 : Integrable fun x => φ x • u x :=
    hul.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have i3 : Integrable fun x => φ (x - v) • u x := by
    have := i1.comp_sub_right v
    simpa using this
  have e1 : ∫ x, φ x • u (x + v) = ∫ x, φ (x - v) • u x := by
    rw [← integral_add_right_eq_self (fun x => φ (x - v) • u x) v]; simp
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfc : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfs : HasCompactSupport fun x => fderiv ℝ φ x v := hφc.fderiv_apply ℝ v
  -- fundamental theorem of calculus
  have ftc : ∀ x, φ (x - v) - φ x = - ∫ r in Ioc (0:ℝ) 1, fderiv ℝ φ (x - r • v) v := by
    intro x
    have h1 : ∀ r ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => φ (x - r • v))
        (-(fderiv ℝ φ (x - r • v) v)) r := by
      intro r _
      have h2 : HasDerivAt (fun r : ℝ => x - r • v) (-v) r := by
        simpa using ((hasDerivAt_id r).smul_const v).const_sub x
      have := (hd1 (x - r • v)).hasFDerivAt.comp_hasDerivAt r h2
      rw [map_neg] at this
      exact this
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_neg] at h3
    simpa using h3.symm
  have hswap1 := int_test hu hul v hfc hfs
  have hφD : Integrable (fun z : E d × ℝ => ((φ z.1 : ℝ) : ℂ) * D (z.1 + z.2 • v))
      (volume.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ.continuous
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
    have h1 := int_shear hD hDl v R
    have h0 : (volume.restrict (Metric.closedBall (0 : E d) R)).prod
        (volume.restrict (Ioc (0:ℝ) 1)) =
        (volume.prod (volume.restrict (Ioc (0:ℝ) 1))).restrict
          (Metric.closedBall (0 : E d) R ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hS : MeasurableSet (Metric.closedBall (0 : E d) R ×ˢ (univ : Set ℝ)) :=
      Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
    rw [h0, ← IntegrableOn, ← integrable_indicator_iff hS] at h1
    have hm : Measurable φ := hφ.continuous.measurable
    refine (h1.norm.const_mul C).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : z.1 ∈ Metric.closedBall (0 : E d) R
    · rw [indicator_of_mem (show z ∈ _ ×ˢ _ from ⟨hz, mem_univ _⟩), norm_mul, Complex.norm_real]
      gcongr
      exact hC _
    · have : φ z.1 = 0 := by
        by_contra h
        exact hz (hR (subset_tsupport _ h))
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      rw [this]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
  calc ∫ x, φ x • (u (x + v) - u x)
      = ∫ x, (φ (x - v) - φ x) • u x := by
        simp_rw [smul_sub, sub_smul]
        rw [integral_sub i1 i2, integral_sub i3 i2, e1]
    _ = - ∫ x, ∫ r in Ioc (0:ℝ) 1, ((fderiv ℝ φ (x - r • v) v : ℝ) : ℂ) * u x := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [ftc x, integral_mul_const, integral_complex_ofReal, Complex.real_smul]
        push_cast; ring
    _ = - ∫ r in Ioc (0:ℝ) 1, ∫ x, ((fderiv ℝ φ (x - r • v) v : ℝ) : ℂ) * u x := by
        rw [integral_integral_swap hswap1]
    _ = ∫ r in Ioc (0:ℝ) 1, ∫ x, ((φ x : ℝ) : ℂ) * D (x + r • v) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
        simp only
        have h1 := H (fun x => φ (x - r • v)) (hφ.comp (contDiff_id.sub contDiff_const))
          (hφc.comp_homeomorph (Homeomorph.subRight (r • v)))
        have h2 : ∀ x, fderiv ℝ (fun x => φ (x - r • v)) x = fderiv ℝ φ (x - r • v) := by
          intro x; 
          have := (hd1 (x - r • v)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (r • v))
          exact this.fderiv
        simp_rw [h2] at h1
        rw [h1, neg_neg,
          ← integral_add_right_eq_self (fun x => ((φ (x - r • v) : ℝ) : ℂ) * D x) (r • v)]
        simp
    _ = ∫ x, ∫ r in Ioc (0:ℝ) 1, ((φ x : ℝ) : ℂ) * D (x + r • v) :=
        (integral_integral_swap hφD).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [integral_const_mul, Complex.real_smul]

lemma transl_grad {d : ℕ} {u : E d → ℂ} {g : Fin d → E d → ℂ} (hu : Measurable u)
    (hg : ∀ i, Measurable (g i)) (h : IsWeakGrad u g) (v : E d) :
    ∀ᵐ x, u (x + v) - u x = ∫ r in Ioc (0:ℝ) 1, ∑ j, ((v j : ℝ) : ℂ) * g j (x + r • v) := by
  have hloc : LocallyIntegrable fun x => ∑ j, ((v j : ℝ) : ℂ) * g j x := by
    refine locallyIntegrable_finsetSum _ fun j _ => ?_
    exact (h.2 j).1.smul ((v j : ℝ) : ℂ)
  refine transl (D := fun x => ∑ j, ((v j : ℝ) : ℂ) * g j x) hu h.1 (by fun_prop) hloc v ?_
  intro φ hφ hφc
  have hfc : ∀ w : E d, Continuous fun x => fderiv ℝ φ x w := fun w =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfs : ∀ w : E d, HasCompactSupport fun x => fderiv ℝ φ x w := fun w => hφc.fderiv_apply ℝ w
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1:ℝ) := by
    ext i
    simp [Pi.single_apply]
  have e1 : ∀ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * u x =
      ∑ j, ((v j : ℝ) : ℂ) * (((fderiv ℝ φ x (EuclideanSpace.single j 1) : ℝ) : ℂ) * u x) := by
    intro x
    conv_lhs => rw [hv, map_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; push_cast [smul_eq_mul]; ring
  have i1 : ∀ j, Integrable fun x =>
      ((fderiv ℝ φ x (EuclideanSpace.single j 1) : ℝ) : ℂ) * u x := fun j => by
    have := h.1.integrable_smul_left_of_hasCompactSupport
      (hfc (EuclideanSpace.single j 1)) (hfs _)
    simpa only [Complex.real_smul] using this
  have i2 : ∀ j, Integrable fun x => ((φ x : ℝ) : ℂ) * g j x := fun j => by
    have := (h.2 j).1.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    simpa only [Complex.real_smul] using this
  simp_rw [e1]
  rw [integral_finsetSum _ fun j _ => (i1 j).const_mul _]
  have e2 : ∀ x, ((φ x : ℝ) : ℂ) * ∑ j, ((v j : ℝ) : ℂ) * g j x =
      ∑ j, ((v j : ℝ) : ℂ) * (((φ x : ℝ) : ℂ) * g j x) := by
    intro x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  simp_rw [e2]
  rw [integral_finsetSum _ fun j _ => (i2 j).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, (h.2 j).2 φ hφ hφc]; ring

lemma transl_line {d : ℕ} {u : E d → ℂ} {g : Fin d → E d → ℂ} (hu : Measurable u)
    (hg : ∀ i, Measurable (g i)) (h : IsWeakGrad u g) (j : Fin d) :
    ∀ᵐ x : E d, ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
      u (x + s • EuclideanSpace.single j (1:ℝ)) - u x =
        ∫ r in Ioc 0 s, g j (x + r • EuclideanSpace.single j (1:ℝ)) := by
  set e : E d := EuclideanSpace.single j (1:ℝ) with he
  have hgj := hg j
  have h1 : ∀ s : ℝ, ∀ᵐ x : E d, u (x + s • e) - u x =
      ∫ r in Ioc (0:ℝ) 1, (s : ℂ) * g j (x + r • (s • e)) := by
    intro s
    filter_upwards [transl_grad hu hg h (s • e)] with x hx
    rw [hx]
    congr 1; ext r
    rw [Finset.sum_eq_single j]
    · simp [he]
    · intro b _ hb; simp [he, hb]
    · simp
  have hmeas : MeasurableSet {z : E d × ℝ | u (z.1 + z.2 • e) - u z.1 =
      ∫ r in Ioc (0:ℝ) 1, (z.2 : ℂ) * g j (z.1 + r • (z.2 • e))} := by
    refine measurableSet_eq_fun (by fun_prop) ?_
    have : StronglyMeasurable fun z : (E d × ℝ) × ℝ =>
        (z.1.2 : ℂ) * g j (z.1.1 + z.2 • (z.1.2 • e)) :=
      (by fun_prop : Measurable _).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure (E d)))
    (ν := volume.restrict (Ioi (0:ℝ)))
    (p := fun x s => u (x + s • e) - u x =
      ∫ r in Ioc (0:ℝ) 1, (s : ℂ) * g j (x + r • (s • e))) hmeas).2
      (Filter.Eventually.of_forall h1)
  filter_upwards [h2] with x hx
  filter_upwards [hx, ae_restrict_mem measurableSet_Ioi] with s hs hs0
  have hs0 : 0 < s := hs0
  rw [hs, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le hs0.le]
  have h3 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun r => g j (x + r • e)) hs0.ne'
  simp_rw [← smul_smul] at h3 ⊢
  simp only [zero_mul, one_mul] at h3
  simp_rw [h3, Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hs0.ne'), one_mul]

/-- `min(1, H a / |u|)`, equal to `1` when `u = 0`. -/
noncomputable def mfac (u : ℂ) (a H : ℝ) : ℝ := if u = 0 then 1 else min 1 (H * a / ‖u‖)

lemma mfac_nonneg {u : ℂ} {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) : 0 ≤ mfac u a H := by
  unfold mfac; split_ifs <;> positivity

lemma phase_lip (z w : ℂ) (hz : z ≠ 0) :
    ‖(starRingEnd ℂ) w / (‖w‖ : ℂ) - (starRingEnd ℂ) z / (‖z‖ : ℂ)‖ ≤ 2 * ‖w - z‖ / ‖z‖ := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  by_cases hw : w = 0
  · subst hw
    simp only [map_zero, norm_zero, zero_div, zero_sub, norm_neg, norm_div, RCLike.norm_conj,
      Complex.norm_real, norm_norm]
    rw [mul_div_assoc, div_self hz0.ne']; norm_num
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hwc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  have e : (starRingEnd ℂ) w / (‖w‖ : ℂ) - (starRingEnd ℂ) z / (‖z‖ : ℂ) =
      ((starRingEnd ℂ) w / (‖w‖ : ℂ) * ((‖z‖ - ‖w‖ : ℝ) : ℂ) + (starRingEnd ℂ) (w - z)) /
        (‖z‖ : ℂ) := by
    push_cast [map_sub]; field_simp; ring
  rw [e, norm_div, Complex.norm_real, norm_norm]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_div, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
    norm_norm, div_self hw0.ne', one_mul, Real.norm_eq_abs]
  have := abs_norm_sub_norm_le z w
  rw [norm_sub_rev z w] at this
  linarith

lemma phase_le_two (z w : ℂ) :
    ‖(starRingEnd ℂ) w / (‖w‖ : ℂ) - (starRingEnd ℂ) z / (‖z‖ : ℂ)‖ ≤ 2 := by
  have h : ∀ z : ℂ, ‖(starRingEnd ℂ) z / (‖z‖ : ℂ)‖ ≤ 1 := by
    intro z
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have := norm_sub_le ((starRingEnd ℂ) w / (‖w‖ : ℂ)) ((starRingEnd ℂ) z / (‖z‖ : ℂ))
  linarith [h z, h w]

lemma phase_pt {d : ℕ} (u0 u1 : ℂ) (a : Fin d → ℝ) (ha : ∀ j, 0 ≤ a j) (i : Fin d) {D H : ℝ}
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hu : ‖u1 - u0‖ ≤ H * (∑ j, a j + D)) :
    a i * ‖(starRingEnd ℂ) u1 / (‖u1‖ : ℂ) - (starRingEnd ℂ) u0 / (‖u0‖ : ℂ)‖ ≤
      2 * D + 2 * d * ∑ j, a j * mfac u0 (a j) H := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max a
  have hd : (1:ℝ) ≤ d := by
    have : 0 < d := i.pos
    exact_mod_cast this
  have hm0 := fun j => mfac_nonneg (u := u0) (ha j) hH
  have hsum : a k * mfac u0 (a k) H ≤ ∑ j, a j * mfac u0 (a j) H :=
    Finset.single_le_sum (f := fun j => a j * mfac u0 (a j) H)
      (fun j _ => mul_nonneg (ha j) (hm0 j)) (Finset.mem_univ k)
  have hS : ∑ j, a j ≤ d * a k := by
    calc ∑ j, a j ≤ ∑ _j : Fin d, a k := Finset.sum_le_sum fun j _ => hk j
      _ = _ := by simp
  set N := ‖(starRingEnd ℂ) u1 / (‖u1‖ : ℂ) - (starRingEnd ℂ) u0 / (‖u0‖ : ℂ)‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have hN2 : N ≤ 2 := phase_le_two u0 u1
  suffices hh : a k * N ≤ 2 * D + 2 * d * (a k * mfac u0 (a k) H) by
    calc a i * N ≤ a k * N := by gcongr; exact hk i
      _ ≤ _ := hh
      _ ≤ _ := by gcongr
  have triv : mfac u0 (a k) H = 1 → a k * N ≤ 2 * D + 2 * d * (a k * mfac u0 (a k) H) := by
    intro h1
    rw [h1, mul_one]
    have h2 : a k * N ≤ a k * 2 := by gcongr; exact ha k
    have h3 : 1 * a k ≤ d * a k := by gcongr; exact ha k
    linarith
  by_cases h0 : u0 = 0
  · exact triv (by simp [mfac, h0])
  rcases le_total 1 (H * a k / ‖u0‖) with h1 | h1
  · exact triv (by simp [mfac, h0, h1])
  have hu0 : 0 < ‖u0‖ := norm_pos_iff.2 h0
  have hm : mfac u0 (a k) H = H * a k / ‖u0‖ := by simp [mfac, h0, h1]
  rw [hm]
  have hN := phase_lip u0 u1 h0
  calc a k * N ≤ a k * (2 * (H * (d * a k + D)) / ‖u0‖) := by
        gcongr
        · exact ha k
        · refine hN.trans ?_
          gcongr
          exact hu.trans (by gcongr)
    _ = 2 * d * (a k * (H * a k / ‖u0‖)) + 2 * D * (H * a k / ‖u0‖) := by ring
    _ ≤ 2 * d * (a k * (H * a k / ‖u0‖)) + 2 * D * 1 := by gcongr
    _ = _ := by ring

@[fun_prop]
lemma mfac_meas {α : Type*} [MeasurableSpace α] {u : α → ℂ} {a H : α → ℝ} (hu : Measurable u)
    (ha : Measurable a) (hH : Measurable H) : Measurable fun x => mfac (u x) (a x) (H x) := by
  unfold mfac
  exact Measurable.ite (hu (measurableSet_singleton 0)) measurable_const (by fun_prop)

/-- Integrating the bound for the phase over `h`, and the truncated Hardy inequality. -/
lemma hardy_ker {d : ℕ} (hd : 1 ≤ d) {p T : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E d → ℂ) (g : Fin d → E d → ℂ), Measurable u →
      (∀ i, Measurable (g i)) → IsWeakGrad u g → ∀ j, ∫⁻ x, ‖g j x‖ₑ ^ p ≠ ⊤ →
      ∫⁻ h, (∫⁻ x, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p) * Ker d T h ≤
        C * ∫⁻ h, Phi p (g j) h * Ker d T h := by
  obtain ⟨C1, hC1, H1⟩ := hardy_trunc hp hT0 hT1
  obtain ⟨C2, hC2, H2⟩ := slice hd hp hT0
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 ‖h‖) ^ p) :=
    ⟨_, rfl⟩
  have hC3t : C3 ≠ ⊤ := by rw [hC3]; exact ker_const hd hT0 (by linarith)
  refine ⟨(1 + C3) * (C1 * C2), by finiteness, ?_⟩
  intro u g hu hg hw j hfin
  have hgj := hg j
  set δ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => by simp only [hδ]; positivity
  set F : ℕ → E d → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (‖g j x‖ ^ p * (max (‖u x‖ / ‖g j x‖) (δ n)) ^ (-T)) with hF
  have hFm : ∀ n, Measurable (F n) := fun n => by simp only [hF]; fun_prop
  have hFb : ∀ n, ∫⁻ x, F n x ≤ C1 * (C2 * ∫⁻ h, Phi p (g j) h * Ker d T h) := by
    intro n
    refine (H1 d (EuclideanSpace.single j 1) u (g j) (δ n) (hδ0 n) hu hgj hfin
      (transl_line hu hg hw j)).trans ?_
    gcongr
    exact H2 _ _ (by simp) hgj
  have hZ : ∫⁻ x, Filter.liminf (fun n => F n x) Filter.atTop ≤
      C1 * (C2 * ∫⁻ h, Phi p (g j) h * Ker d T h) := by
    refine (lintegral_liminf_le hFm).trans ?_
    refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hFb n)
  have hpt : ∀ x, ∫⁻ h : E d, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p * Ker d T h ≤
      (1 + C3) * Filter.liminf (fun n => F n x) Filter.atTop := by
    intro x
    by_cases h0 : g j x = 0
    · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    have hn : 0 < ‖g j x‖ := norm_pos_iff.2 h0
    by_cases hu0 : u x = 0
    · have : Filter.Tendsto (fun n => F n x) Filter.atTop (nhds ⊤) := by
        have e : ∀ n, F n x = ENNReal.ofReal (‖g j x‖ ^ p * ((n:ℝ) + 1) ^ T) := by
          intro n
          simp only [hF, hu0, norm_zero, zero_div]
          rw [max_eq_right (hδ0 n).le]
          congr 2
          simp only [hδ]
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
        simp_rw [e]
        refine ENNReal.tendsto_ofReal_atTop.comp ?_
        refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
        refine (tendsto_rpow_atTop hT0).comp ?_
        exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      rw [this.liminf_eq, ENNReal.mul_top (by simp)]
      exact le_top
    · have hun : 0 < ‖u x‖ := norm_pos_iff.2 hu0
      set R := ‖u x‖ / ‖g j x‖ with hR
      have hR0 : 0 < R := by positivity
      have hev : ∀ᶠ n in Filter.atTop, F n x = ENNReal.ofReal (‖g j x‖ ^ p * R ^ (-T)) := by
        have : ∀ᶠ n in Filter.atTop, δ n < R :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hR0)
        filter_upwards [this] with n hn
        simp only [hF]
        rw [max_eq_left hn.le]
      have hlim : Filter.liminf (fun n => F n x) Filter.atTop =
          ENNReal.ofReal (‖g j x‖ ^ p * R ^ (-T)) := by
        rw [Filter.liminf_congr hev]; simp
      rw [hlim]
      have e : ∀ h : E d, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p * Ker d T h =
          ENNReal.ofReal (‖g j x‖ ^ p) *
            ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + T)) * (min 1 (‖h‖ / R)) ^ p) := by
        intro h
        have hm : mfac (u x) ‖g j x‖ ‖h‖ = min 1 (‖h‖ / R) := by
          simp only [mfac, hu0, ite_false, hR]
          congr 1; field_simp
        have hm0 : 0 ≤ min 1 (‖h‖ / R) := by positivity
        rw [hm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), Ker,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow hn.le hm0]
        congr 1; ring
      simp_rw [e]
      rw [lintegral_const_mul _ (by fun_prop), ker_scale hR0, ← hC3,
        ENNReal.ofReal_mul (by positivity)]
      calc _ = C3 * (ENNReal.ofReal (‖g j x‖ ^ p) * ENNReal.ofReal (R ^ (-T))) := by ring
        _ ≤ _ := by gcongr; exact le_add_self
  have hKm := Ker_meas d T
  calc ∫⁻ h, (∫⁻ x, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p) * Ker d T h
      = ∫⁻ h, ∫⁻ x, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p * Ker d T h := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_mul_const _ (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ h, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) ^ p * Ker d T h :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ x, (1 + C3) * Filter.liminf (fun n => F n x) Filter.atTop := lintegral_mono hpt
    _ = (1 + C3) * ∫⁻ x, Filter.liminf (fun n => F n x) Filter.atTop :=
        lintegral_const_mul _ (Measurable.liminf hFm)
    _ ≤ (1 + C3) * (C1 * (C2 * ∫⁻ h, Phi p (g j) h * Ker d T h)) := by gcongr
    _ = _ := by ring

lemma scale_ker {d : ℕ} {T : ℝ} (hT0 : 0 < T) {f : E d → ℝ≥0∞} (hf : Measurable f) {r : ℝ}
    (hr : r ∈ Ioc (0:ℝ) 1) :
    ∫⁻ h, f (r • h) * Ker d T h ≤ ∫⁻ h, f h * Ker d T h := by
  have hr0 : 0 < r := hr.1
  have e : ∀ h : E d, f (r • h) * Ker d T h =
      ENNReal.ofReal (r ^ ((d:ℝ) + T)) * (f (r • h) * Ker d T (r • h)) := by
    intro h
    have : Ker d T h = ENNReal.ofReal (r ^ ((d:ℝ) + T)) * Ker d T (r • h) := by
      unfold Ker
      rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hr0]
      simp
    rw [this]; ring
  simp_rw [e]
  rw [lintegral_const_mul _ (by fun_prop),
    lint_smul (f := fun h => f h * Ker d T h) (by fun_prop) hr0, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have : r ^ ((d:ℝ) + T) * (r ^ d)⁻¹ ≤ 1 := by
    rw [Real.rpow_add hr0, Real.rpow_natCast]
    have h1 : r ^ T ≤ 1 := Real.rpow_le_one hr0.le hr.2 hT0.le
    have h2 : r ^ d ≠ 0 := by positivity
    calc _ = r ^ T := by field_simp
      _ ≤ 1 := h1
  calc _ ≤ ENNReal.ofReal 1 * ∫⁻ h, f h * Ker d T h := by gcongr
    _ = _ := by simp

lemma jensen01 {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in Ioc (0:ℝ) 1, f r) ^ p ≤ ∫⁻ r in Ioc (0:ℝ) 1, f r ^ p := by
  have hprob : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hp0 : 0 < p := by linarith
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := f)
    (p := 1) (q := p) zero_lt_one hp hf.aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, one_div, inv_one] at h
  calc _ ≤ ((∫⁻ r in Ioc (0:ℝ) 1, f r ^ p) ^ p⁻¹) ^ p := by gcongr
    _ = _ := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

lemma three_rpow {p : ℝ} (hp : 1 ≤ p) (x y z : ℝ≥0∞) :
    (x + (y + z)) ^ p ≤ 4 ^ p * (x ^ p + (y ^ p + z ^ p)) := by
  have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow x (y + z) hp
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow y z hp
  have h3 : (1:ℝ≥0∞) ≤ 2 ^ (p - 1) := by
    rcases hp.eq_or_lt with h | h
    · simp [← h]
    · exact ENNReal.one_le_rpow (by norm_num) (by linarith)
  have h4 : (2:ℝ≥0∞) ^ (p - 1) ≤ 2 ^ p := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5 : (4:ℝ≥0∞) ^ p = 2 ^ p * 2 ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; norm_num
  calc _ ≤ 2 ^ (p - 1) * (x ^ p + (y + z) ^ p) := h1
    _ ≤ 2 ^ (p - 1) * (2 ^ (p - 1) * x ^ p + 2 ^ (p - 1) * (y ^ p + z ^ p)) := by
        gcongr
        exact le_mul_of_one_le_left' h3
    _ = 2 ^ (p - 1) * 2 ^ (p - 1) * (x ^ p + (y ^ p + z ^ p)) := by ring
    _ ≤ _ := by rw [h5]; gcongr

lemma phaseGrad_eq {d : ℕ} (u : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) (x : E d) :
    phaseGrad u g i x = (starRingEnd ℂ) (u x) / (‖u x‖ : ℂ) * g i x := by
  unfold phaseGrad
  split_ifs with h
  · simp [h]
  · ring

/-- Mean oscillation along the segment from `x` to `x + h`. -/
noncomputable def segOsc {d : ℕ} (g : Fin d → E d → ℂ) (h x : E d) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (0:ℝ) 1, ∑ j, ‖g j (x + r • h) - g j x‖ₑ

lemma phase_incr {d : ℕ} {u : E d → ℂ} {g : Fin d → E d → ℂ} (hu : Measurable u)
    (hg : ∀ i, Measurable (g i)) (hw : IsWeakGrad u g) (i : Fin d) (h : E d) :
    ∀ᵐ x, ‖phaseGrad u g i (x + h) - phaseGrad u g i x‖ₑ ≤
      ‖g i (x + h) - g i x‖ₑ + (2 * segOsc g h x +
        2 * d * ∑ j, ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖)) := by
  filter_upwards [transl_grad hu hg hw h] with x hx
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by
    have : 0 < d := i.pos
    exact_mod_cast this.ne'
  by_cases hD : segOsc g h x = ⊤
  · rw [hD, ENNReal.mul_top (by norm_num)]; simp
  set D := (segOsc g h x).toReal with hDdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDe : segOsc g h x = ENNReal.ofReal D := (ENNReal.ofReal_toReal hD).symm
  have hinc : ‖u (x + h) - u x‖ ≤ ‖h‖ * (∑ j, ‖g j x‖ + D) := by
    have h1 : ‖u (x + h) - u x‖ₑ ≤ ENNReal.ofReal (‖h‖ * (∑ j, ‖g j x‖ + D)) := by
      rw [hx]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ r in Ioc (0:ℝ) 1, ‖∑ j, ((h j : ℝ) : ℂ) * g j (x + r • h)‖ₑ
          ≤ ∫⁻ r in Ioc (0:ℝ) 1, ‖h‖ₑ * (∑ j, ‖g j x‖ₑ + ∑ j, ‖g j (x + r • h) - g j x‖ₑ) := by
            refine lintegral_mono fun r => ?_
            refine (eNorm_sum_le _ _).trans ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [eNorm_mul]
            have a1 : ‖((h j : ℝ) : ℂ)‖ₑ ≤ ‖h‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm]
              apply ENNReal.ofReal_le_ofReal
              rw [Complex.norm_real]
              exact PiLp.norm_apply_le h j
            have a2 : ‖g j (x + r • h)‖ₑ ≤ ‖g j x‖ₑ + ‖g j (x + r • h) - g j x‖ₑ := by
              calc ‖g j (x + r • h)‖ₑ = ‖g j x + (g j (x + r • h) - g j x)‖ₑ := by congr 1; ring
                _ ≤ _ := eNorm_add_le _ _
            gcongr
        _ = ‖h‖ₑ * (∑ j, ‖g j x‖ₑ + segOsc g h x) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
            simp [segOsc]
        _ = _ := by
            rw [hDe, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_add (by positivity) hD0,
              ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
            simp only [ofReal_norm]
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hpt := phase_pt (u x) (u (x + h)) (fun j => ‖g j x‖) (fun j => norm_nonneg _) i hD0
    (norm_nonneg h) hinc
  have hm : ∀ j, 0 ≤ ‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖ := fun j =>
    mul_nonneg (norm_nonneg _) (mfac_nonneg (norm_nonneg _) (norm_nonneg _))
  have e : phaseGrad u g i (x + h) - phaseGrad u g i x =
      (starRingEnd ℂ) (u (x + h)) / (‖u (x + h)‖ : ℂ) * (g i (x + h) - g i x) +
      g i x * ((starRingEnd ℂ) (u (x + h)) / (‖u (x + h)‖ : ℂ) -
        (starRingEnd ℂ) (u x) / (‖u x‖ : ℂ)) := by
    rw [phaseGrad_eq, phaseGrad_eq]; ring
  have hle1 : ‖(starRingEnd ℂ) (u (x + h)) / (‖u (x + h)‖ : ℂ)‖ ≤ 1 := by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hreal : ‖phaseGrad u g i (x + h) - phaseGrad u g i x‖ ≤ ‖g i (x + h) - g i x‖ +
      (2 * D + 2 * d * ∑ j, ‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine add_le_add ?_ hpt
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  rw [← ofReal_norm, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  have hs : 0 ≤ ∑ j, ‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖ := Finset.sum_nonneg fun j _ => hm j
  rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun j _ => hm j), hDe]
  simp

lemma sum_rpow {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (f : Fin d → ℝ≥0∞) :
    (∑ j, f j) ^ p ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ j, f j ^ p := by
  simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ) f hp

theorem core {d : ℕ} (hd : 1 ≤ d) {p T : ℝ} (hp : 1 ≤ p) (hT0 : 0 < T) (hT1 : T < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E d → ℂ) (g : Fin d → E d → ℂ), Measurable u →
      (∀ i, Measurable (g i)) → IsWeakGrad u g → (∀ j, ∫⁻ x, ‖g j x‖ₑ ^ p ≠ ⊤) → ∀ i,
      ∫⁻ h, Phi p (phaseGrad u g i) h * Ker d T h ≤
        C * ∑ j, ∫⁻ h, Phi p (g j) h * Ker d T h := by
  obtain ⟨C0, hC0, H0⟩ := hardy_ker hd hp hT0 hT1
  have hp0 : 0 < p := by linarith
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = (d : ℝ≥0∞) ^ (p - 1) := ⟨_, rfl⟩
  have hc1t : c1 ≠ ⊤ := by
    rw [hc1]; exact ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = (2 * d : ℝ≥0∞) ^ p := ⟨_, rfl⟩
  have hc2t : c2 ≠ ⊤ := by
    rw [hc2]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le (by finiteness)
  have h2t : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)
  have h4t : (4 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp)
  refine ⟨4 ^ p * (1 + (2 ^ p * c1 + c2 * c1 * C0)), by finiteness, ?_⟩
  intro u g hu hg hw hfin i
  have hK := Ker_meas d T
  have hΦ : ∀ j, Measurable (Phi p (g j)) := fun j => Phi_meas p (hg j)
  set m : Fin d → E d → E d → ℝ≥0∞ := fun j h x =>
    ENNReal.ofReal (‖g j x‖ * mfac (u x) ‖g j x‖ ‖h‖) with hm
  have hmm : ∀ j, Measurable fun z : E d × E d => m j z.1 z.2 := fun j => by
    simp only [hm]; fun_prop
  have hmm1 : ∀ j h, Measurable fun x : E d => m j h x := fun j h => by
    simp only [hm]; fun_prop
  -- bound for fixed `h`
  have hh : ∀ h, Phi p (phaseGrad u g i) h ≤ 4 ^ p * (Phi p (g i) h +
      (2 ^ p * c1 * (∑ j, ∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) +
        c2 * c1 * ∑ j, ∫⁻ x, m j h x ^ p)) := by
    intro h
    have hseg : ∀ x, segOsc g h x ^ p ≤
        c1 * ∑ j, ∫⁻ r in Ioc (0:ℝ) 1, ‖g j (x + r • h) - g j x‖ₑ ^ p := by
      intro x
      unfold segOsc
      refine (jensen01 hp (by fun_prop)).trans ?_
      calc _ ≤ ∫⁻ r in Ioc (0:ℝ) 1, c1 * ∑ j, ‖g j (x + r • h) - g j x‖ₑ ^ p :=
            lintegral_mono fun r => by rw [hc1]; exact sum_rpow hp _
        _ = _ := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (by fun_prop)]
    have hsegm : ∀ j, Measurable fun x : E d =>
        ∫⁻ r in Ioc (0:ℝ) 1, ‖g j (x + r • h) - g j x‖ₑ ^ p := fun j =>
      Measurable.lintegral_prod_right'
        (f := fun z : E d × ℝ => ‖g j (z.1 + z.2 • h) - g j z.1‖ₑ ^ p) (by fun_prop)
    calc Phi p (phaseGrad u g i) h
        ≤ ∫⁻ x, 4 ^ p * (‖g i (x + h) - g i x‖ₑ ^ p +
            (2 ^ p * (c1 * ∑ j, ∫⁻ r in Ioc (0:ℝ) 1, ‖g j (x + r • h) - g j x‖ₑ ^ p) +
              c2 * (c1 * ∑ j, m j h x ^ p))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [phase_incr hu hg hw i h] with x hx
          calc _ ≤ (‖g i (x + h) - g i x‖ₑ + (2 * segOsc g h x +
                  2 * d * ∑ j, m j h x)) ^ p := by gcongr
            _ ≤ _ := three_rpow hp _ _ _
            _ ≤ _ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                  ← hc2]
                gcongr
                · exact hseg x
                · rw [hc1]; exact sum_rpow hp _
      _ = 4 ^ p * (Phi p (g i) h +
            (2 ^ p * (c1 * ∑ j, ∫⁻ x, ∫⁻ r in Ioc (0:ℝ) 1, ‖g j (x + r • h) - g j x‖ₑ ^ p) +
              c2 * (c1 * ∑ j, ∫⁻ x, m j h x ^ p))) := by
          have m1 : Measurable fun x : E d => ∑ j, ∫⁻ r in Ioc (0:ℝ) 1,
              ‖g j (x + r • h) - g j x‖ₑ ^ p := Finset.measurable_fun_sum _ fun j _ => hsegm j
          have m2 : Measurable fun x : E d => ∑ j, m j h x ^ p :=
            Finset.measurable_fun_sum _ fun j _ => (hmm1 j h).pow_const p
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ m1, lintegral_const_mul _ (by fun_prop),
            lintegral_const_mul _ m2, lintegral_finsetSum _ (fun j _ => hsegm j),
            lintegral_finsetSum _ (fun j _ => (hmm1 j h).pow_const p)]
          rfl
      _ = _ := by
          have : ∀ j, ∫⁻ x, ∫⁻ r in Ioc (0:ℝ) 1, ‖g j (x + r • h) - g j x‖ₑ ^ p =
              ∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h) := fun j =>
            lintegral_lintegral_swap (by fun_prop)
          simp_rw [this, mul_assoc]
  -- integrate in `h`
  have hrm : ∀ j, Measurable fun h : E d => ∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h) := fun j =>
    Measurable.lintegral_prod_right' (f := fun z : E d × ℝ => Phi p (g j) (z.2 • z.1))
      (by fun_prop)
  have hr : ∀ j, ∫⁻ h, (∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) * Ker d T h ≤
      ∫⁻ h, Phi p (g j) h * Ker d T h := by
    intro j
    calc _ = ∫⁻ h, ∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h) * Ker d T h := by
          refine lintegral_congr fun h => ?_
          rw [lintegral_mul_const _ (by fun_prop)]
      _ = ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ h, Phi p (g j) (r • h) * Ker d T h :=
          lintegral_lintegral_swap (by fun_prop)
      _ ≤ ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ h, Phi p (g j) h * Ker d T h :=
          setLIntegral_mono' measurableSet_Ioc fun r hr => scale_ker hT0 (hΦ j) hr
      _ = _ := by simp
  have hmmi : ∀ j, Measurable fun h : E d => ∫⁻ x, m j h x ^ p := fun j =>
    Measurable.lintegral_prod_right' (f := fun z : E d × E d => m j z.1 z.2 ^ p)
      ((hmm j).pow_const p)
  set S := ∑ j, ∫⁻ h, Phi p (g j) h * Ker d T h with hS
  calc ∫⁻ h, Phi p (phaseGrad u g i) h * Ker d T h
      ≤ ∫⁻ h, 4 ^ p * (Phi p (g i) h * Ker d T h +
        (2 ^ p * c1 * (∑ j, (∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) * Ker d T h) +
        c2 * c1 * ∑ j, (∫⁻ x, m j h x ^ p) * Ker d T h)) := by
        refine lintegral_mono fun h => ?_
        refine (mul_le_mul_left (hh h) (Ker d T h)).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ = 4 ^ p * ((∫⁻ h, Phi p (g i) h * Ker d T h) +
        (2 ^ p * c1 * (∑ j, ∫⁻ h, (∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) * Ker d T h) +
        c2 * c1 * ∑ j, ∫⁻ h, (∫⁻ x, m j h x ^ p) * Ker d T h)) := by
        have m1 : Measurable fun h : E d => ∑ j, (∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) *
            Ker d T h := Finset.measurable_fun_sum _ fun j _ => (hrm j).mul hK
        have m2 : Measurable fun h : E d => ∑ j, (∫⁻ x, m j h x ^ p) * Ker d T h :=
          Finset.measurable_fun_sum _ fun j _ => (hmmi j).mul hK
        have m3 : ∀ j ∈ Finset.univ, Measurable fun h : E d =>
            (∫⁻ r in Ioc (0:ℝ) 1, Phi p (g j) (r • h)) * Ker d T h := fun j _ => (hrm j).mul hK
        have m4 : ∀ j ∈ Finset.univ, Measurable fun h : E d =>
            (∫⁻ x, m j h x ^ p) * Ker d T h := fun j _ => (hmmi j).mul hK
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
          lintegral_add_left (by fun_prop), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
          lintegral_finsetSum _ m3, lintegral_finsetSum _ m4]
    _ ≤ 4 ^ p * (S + (2 ^ p * c1 * S + c2 * c1 * (C0 * S))) := by
        gcongr 4 ^ p * (?_ + (2 ^ p * c1 * ?_ + c2 * c1 * ?_))
        · exact Finset.single_le_sum (f := fun j => ∫⁻ h, Phi p (g j) h * Ker d T h)
            (fun _ _ => bot_le) (Finset.mem_univ i)
        · exact Finset.sum_le_sum fun j _ => hr j
        · rw [hS, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => H0 u g hu hg hw j (hfin j)
    _ = _ := by ring

lemma slob_meas {d : ℕ} (α : ℝ) {f : E d → ℂ} (hf : Measurable f) :
    Measurable fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ α := by fun_prop

lemma slob_congr {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) {f f' : E d → ℂ} (h : f =ᵐ[volume] f') :
    slobodeckij σ p f = slobodeckij σ p f' := by
  unfold slobodeckij
  congr 1
  apply eLpNorm_congr_ae
  have h1 : ∀ᵐ z : E d × E d ∂(volume.prod volume), f z.1 = f' z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ z : E d × E d ∂(volume.prod volume), f z.2 = f' z.2 :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h1, h2] with z a b
  rw [a, b]

lemma slob_pow {d : ℕ} {σ : ℝ} (hσ : 0 < σ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : E d → ℂ}
    (hf : Measurable f) :
    slobodeckij σ p f ^ p.toReal = ∫⁻ h, Phi p.toReal f h * Ker d (σ * p.toReal) h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set q := p.toReal with hqdef
  have hK := Ker_meas d (σ * q)
  rw [slobodeckij, ite_eq_right hσ.ne', eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (slob_meas _ hf).aestronglyMeasurable, ← ENNReal.rpow_mul, ← hqdef, one_div,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
  have e : ∀ z : E d × E d, ‖‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d:ℝ) / q + σ)‖ₑ ^ q =
      ‖f z.2 - f z.1‖ₑ ^ q * Ker d (σ * q) (z.2 - z.1) := by
    intro z
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, Ker,
      ← ENNReal.ofReal_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), norm_sub_rev (f z.2), norm_sub_rev z.2,
      Real.rpow_neg (by positivity), div_eq_mul_inv]
    congr 4
    field_simp
  simp_rw [e]
  rw [lintegral_prod _ (by fun_prop)]
  calc ∫⁻ x, ∫⁻ y, ‖f y - f x‖ₑ ^ q * Ker d (σ * q) (y - x)
      = ∫⁻ x, ∫⁻ h, ‖f (x + h) - f x‖ₑ ^ q * Ker d (σ * q) h := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_add_left_eq_self _ x]
        simp
    _ = ∫⁻ h, ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ q * Ker d (σ * q) h :=
        lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_mul_const _ (by fun_prop)]; rfl

lemma weakGrad_unique {d : ℕ} {ψ : E d → ℂ} {g g' : Fin d → E d → ℂ} (h : IsWeakGrad ψ g)
    (h' : IsWeakGrad ψ g') (i : Fin d) : g i =ᵐ[volume] g' i := by
  refine ae_eq_of_integral_contDiff_smul_eq (h.2 i).1 (h'.2 i).1 fun φ hφ hφc => ?_
  have h1 := (h.2 i).2 φ hφ hφc
  have h2 := (h'.2 i).2 φ hφ hφc
  rw [h1] at h2
  simpa only [Complex.real_smul] using neg_injective h2

lemma locInt_congr {d : ℕ} {f f' : E d → ℂ} (h : f =ᵐ[volume] f') (hf : LocallyIntegrable f) :
    LocallyIntegrable f' := by
  rw [locallyIntegrable_iff] at hf ⊢
  exact fun K hK => (hf K hK).congr (ae_restrict_of_ae h)

lemma weakGrad_congr {d : ℕ} {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ} (h : IsWeakGrad ψ g)
    (hψ : ψ =ᵐ[volume] ψ') (hg : ∀ i, g i =ᵐ[volume] g' i) : IsWeakGrad ψ' g' := by
  refine ⟨locInt_congr hψ h.1, fun i => ⟨locInt_congr (hg i) (h.2 i).1, fun φ hφ hφc => ?_⟩⟩
  have h1 := (h.2 i).2 φ hφ hφc
  have e1 : ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ' x =
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hψ] with x hx; rw [hx]
  have e2 : ∫ x, ((φ x : ℝ) : ℂ) * g' i x = ∫ x, ((φ x : ℝ) : ℂ) * g i x := by
    refine integral_congr_ae ?_
    filter_upwards [hg i] with x hx; rw [hx]
  rw [e1, e2, h1]

lemma phaseGrad_congr {d : ℕ} {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ}
    (hψ : ψ =ᵐ[volume] ψ') (hg : ∀ i, g i =ᵐ[volume] g' i) (i : Fin d) :
    phaseGrad ψ g i =ᵐ[volume] phaseGrad ψ' g' i := by
  filter_upwards [hψ, hg i] with x h1 h2
  simp only [phaseGrad, h1, h2]

lemma phaseGrad_meas {d : ℕ} {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (hψ : Measurable ψ)
    (hg : ∀ i, Measurable (g i)) (i : Fin d) : Measurable (phaseGrad ψ g i) := by
  have := hg i
  have e : phaseGrad ψ g i = fun x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ) * g i x :=
    funext fun x => phaseGrad_eq ψ g i x
  rw [e]
  have h1 : Measurable fun x => (starRingEnd ℂ) (ψ x) := Complex.continuous_conj.measurable.comp hψ
  fun_prop

/-- The seminorm bound for one component. -/
lemma slob_bound {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : (p ≠ ⊤ ∧ σ < 1 / p.toReal) ∨ σ = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : E d → ℂ) (g : Fin d → E d → ℂ), Measurable u →
      (∀ i, Measurable (g i)) → IsWeakGrad u g → (∀ j, eLpNorm (g j) p volume ≠ ⊤) → ∀ i,
      slobodeckij σ p (phaseGrad u g i) ≤ C * ∑ j, slobodeckij σ p (g j) := by
  rcases hσ.eq_or_lt with h0 | hσ0
  · exact ⟨0, by simp, fun u g _ _ _ _ i => by simp [slobodeckij, ← h0]⟩
  obtain ⟨hpt, hσp⟩ : p ≠ ⊤ ∧ σ < 1 / p.toReal := hs.resolve_right hσ0.ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  obtain ⟨C, hC, H⟩ := core hd (p := p.toReal) (T := σ * p.toReal) hq1 (by positivity)
    (by rwa [lt_div_iff₀ hq] at hσp)
  refine ⟨(C * d) ^ (p.toReal)⁻¹, ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hC (by simp)), ?_⟩
  intro u g hu hg hw hfin i
  have h1 := H u g hu hg hw (fun j => by
    have h2 := hfin j
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hg j).aestronglyMeasurable] at h2
    intro h3
    rw [h3] at h2
    exact h2 (ENNReal.top_rpow_of_pos (by positivity))) i
  rw [← slob_pow hσ0 hp hpt (phaseGrad_meas hu hg i)] at h1
  simp_rw [← slob_pow hσ0 hp hpt (hg _)] at h1
  set S := ∑ j, slobodeckij σ p (g j) with hS
  have h2 : ∑ j, slobodeckij σ p (g j) ^ p.toReal ≤ d * S ^ p.toReal := by
    calc _ ≤ ∑ _j : Fin d, S ^ p.toReal := by
          refine Finset.sum_le_sum fun j _ => ?_
          gcongr
          exact Finset.single_le_sum (f := fun j => slobodeckij σ p (g j))
            (fun _ _ => bot_le) (Finset.mem_univ j)
      _ = _ := by simp
  have h3 : slobodeckij σ p (phaseGrad u g i) ^ p.toReal ≤ C * d * S ^ p.toReal := by
    refine h1.trans ?_
    rw [mul_assoc]; gcongr
  calc slobodeckij σ p (phaseGrad u g i)
      = (slobodeckij σ p (phaseGrad u g i) ^ p.toReal) ^ (p.toReal)⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]
    _ ≤ (C * d * S ^ p.toReal) ^ (p.toReal)⁻¹ := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

theorem sufficiency {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : (p ≠ ⊤ ∧ s < 1 + 1 / p.toReal) ∨ s = 1) : PhaseGradBounded d s p := by
  obtain ⟨σ, rfl⟩ : ∃ σ, s = 1 + σ := ⟨s - 1, by ring⟩
  have hσ0 : 0 ≤ σ := by linarith
  have hs' : (p ≠ ⊤ ∧ σ < 1 / p.toReal) ∨ σ = 0 := by
    rcases hs with ⟨a, b⟩ | h
    · exact Or.inl ⟨a, by linarith⟩
    · exact Or.inr (by linarith)
  have hσ1 : σ < 1 := by
    rcases hs' with ⟨a, b⟩ | h
    · refine b.trans_le ?_
      have : 1 ≤ p.toReal := by
        rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) a).2 hp
      rw [div_le_one (by linarith)]; exact this
    · linarith
  have hfr : Int.fract σ = σ := Int.fract_eq_self.2 ⟨hσ0, hσ1⟩
  have hfr' : Int.fract (1 + σ) = σ := by rw [Int.fract_one_add]; exact hfr
  have hfl : ⌊σ⌋₊ = 0 := Nat.floor_eq_zero.2 hσ1
  have hfl' : ⌊1 + σ⌋₊ = 1 := by
    rw [add_comm, Nat.floor_add_one hσ0, hfl]
  obtain ⟨C, hC, H⟩ := slob_bound hd hσ0 hp hs'
  set K : ℝ≥0∞ := d * (1 + C) with hK
  have hKt : K ≠ ⊤ := by finiteness
  have hK0 : K ≠ 0 := by
    have : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp [hK, this]
  refine ⟨K.toNNReal, ?_⟩
  intro ψ g hw _
  rw [ENNReal.coe_toNNReal hKt]
  have e1 : 1 + σ - 1 = σ := by ring
  simp only [sobolevNorm, e1, hfr, hfr', hfl, hfl', sobolevNormAux]
  suffices h : (∑ i, (eLpNorm (phaseGrad ψ g i) p volume + slobodeckij σ p (phaseGrad ψ g i))) / K ≤
      ⨅ (g' : Fin d → E d → ℂ) (_ : IsWeakGrad ψ g'),
        ∑ i, (eLpNorm (g' i) p volume + slobodeckij σ p (g' i)) by
    rw [ENNReal.div_le_iff' hK0 hKt] at h
    refine h.trans ?_
    gcongr
    exact le_add_self
  refine le_iInf₂ fun g' hw' => ?_
  rw [ENNReal.div_le_iff' hK0 hKt]
  -- measurable representatives
  have hψm := hw.1.aestronglyMeasurable
  have hgm := fun i => (hw'.2 i).1.aestronglyMeasurable
  set ψ' := hψm.mk ψ
  set g'' : Fin d → E d → ℂ := fun i => (hgm i).mk (g' i)
  have hψ' : ψ =ᵐ[volume] ψ' := hψm.ae_eq_mk
  have hg'' : ∀ i, g' i =ᵐ[volume] g'' i := fun i => (hgm i).ae_eq_mk
  have hψ'm : Measurable ψ' := hψm.stronglyMeasurable_mk.measurable
  have hg''m : ∀ i, Measurable (g'' i) := fun i => (hgm i).stronglyMeasurable_mk.measurable
  have hw'' : IsWeakGrad ψ' g'' := weakGrad_congr hw' hψ' hg''
  have hG : ∀ i, phaseGrad ψ g i =ᵐ[volume] phaseGrad ψ' g'' i :=
    phaseGrad_congr hψ' fun i => (weakGrad_unique hw hw' i).trans (hg'' i)
  simp_rw [fun i => eLpNorm_congr_ae (p := p) (hG i), fun i => slob_congr σ p (hG i),
    fun i => eLpNorm_congr_ae (p := p) (hg'' i), fun i => slob_congr σ p (hg'' i)]
  by_cases hfin : ∀ j, eLpNorm (g'' j) p volume ≠ ⊤
  swap
  · push Not at hfin
    obtain ⟨j, hj⟩ := hfin
    have : ∑ i, (eLpNorm (g'' i) p volume + slobodeckij σ p (g'' i)) = ⊤ := by
      rw [ENNReal.sum_eq_top]
      exact ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩
    rw [this, ENNReal.mul_top hK0]; exact le_top
  set S := ∑ i, (eLpNorm (g'' i) p volume + slobodeckij σ p (g'' i)) with hS
  have hb : ∀ i, eLpNorm (phaseGrad ψ' g'' i) p volume + slobodeckij σ p (phaseGrad ψ' g'' i) ≤
      (1 + C) * S := by
    intro i
    have a1 : eLpNorm (phaseGrad ψ' g'' i) p volume ≤ S := by
      calc _ ≤ eLpNorm (g'' i) p volume := by
            refine eLpNorm_mono_ae (phaseGrad_meas hψ'm hg''m i).aestronglyMeasurable
              (Filter.Eventually.of_forall fun x => ?_)
            rw [phaseGrad_eq, norm_mul]
            refine mul_le_of_le_one_left (norm_nonneg _) ?_
            rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
            exact div_self_le_one _
        _ ≤ eLpNorm (g'' i) p volume + slobodeckij σ p (g'' i) := le_self_add
        _ ≤ S := Finset.single_le_sum
            (f := fun i => eLpNorm (g'' i) p volume + slobodeckij σ p (g'' i))
            (fun _ _ => bot_le) (Finset.mem_univ i)
    have a2 : slobodeckij σ p (phaseGrad ψ' g'' i) ≤ C * S := by
      refine (H ψ' g'' hψ'm hg''m hw'' hfin i).trans ?_
      gcongr
      exact Finset.sum_le_sum fun j _ => le_add_self
    calc _ ≤ S + C * S := add_le_add a1 a2
      _ = _ := by ring
  calc _ ≤ ∑ _i : Fin d, (1 + C) * S := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp [hK]; ring

/-! ### Smooth compactly supported functions lie in every `W^{s,p}` -/

lemma weakGrad_smooth {d : ℕ} {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IsWeakGrad (fun x => ((φ x : ℝ) : ℂ))
      (fun i x => ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
  have hfc : ∀ w : E d, Continuous fun x => fderiv ℝ φ x w := fun w =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨(Complex.continuous_ofReal.comp hφ.continuous).locallyIntegrable, fun i =>
    ⟨(Complex.continuous_ofReal.comp (hfc _)).locallyIntegrable, fun η hη hηc => ?_⟩⟩
  have hηf : Continuous fun x => fderiv ℝ η x (EuclideanSpace.single i (1:ℝ)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E d)))
    (f := φ) (g := η) (v := EuclideanSpace.single i 1)
    (((hfc _).mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
    ((hφ.continuous.mul hηf).integrable_of_hasCompactSupport hφc.mul_right)
    ((hφ.continuous.mul hη.continuous).integrable_of_hasCompactSupport hφc.mul_right)
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hη.differentiable (by simp) x)
  have e1 : ∀ x, ((fderiv ℝ η x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ((φ x : ℝ) : ℂ) =
      ((φ x * fderiv ℝ η x (EuclideanSpace.single i 1) : ℝ) : ℂ) := fun x => by push_cast; ring
  have e2 : ∀ x, ((η x : ℝ) : ℂ) * ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) =
      ((fderiv ℝ φ x (EuclideanSpace.single i 1) * η x : ℝ) : ℂ) := fun x => by push_cast; ring
  simp_rw [e1, e2]
  rw [integral_complex_ofReal, integral_complex_ofReal, h]; push_cast; rfl

lemma slob_smooth {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {φ : E d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    slobodeckij σ p (fun x => ((φ x : ℝ) : ℂ)) < ⊤ := by
  rcases hσ0.eq_or_lt with h0 | hσ
  · simp [slobodeckij, ← h0]
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hφm : Measurable φ := hφ.continuous.measurable
  have hm : Measurable fun x => ((φ x : ℝ) : ℂ) := by fun_prop
  -- the basic bound
  have hb : ∀ x y : E d, ‖((φ x : ℝ) : ℂ) - ((φ y : ℝ) : ℂ)‖ ≤ (L + 2 * B) * min 1 ‖x - y‖ := by
    intro x y
    rw [← Complex.ofReal_sub, Complex.norm_real]
    have h1 : ‖φ x - φ y‖ ≤ L * ‖x - y‖ := by
      have := hL.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h2 : ‖φ x - φ y‖ ≤ 2 * B := by
      have := norm_sub_le (φ x) (φ y)
      linarith [hB x, hB y]
    have hL0 : (0:ℝ) ≤ L := L.2
    rcases le_total 1 ‖x - y‖ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have : 0 ≤ 2 * B * ‖x - y‖ := by positivity
      linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = L + 2 * B := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM] at hb
  by_cases hpt : p = ⊤
  · subst hpt
    rw [slobodeckij, ite_eq_right hσ.ne', eLpNorm_exponent_top (slob_meas _ hm).aestronglyMeasurable]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := M) (Filter.Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_top, div_zero, zero_add]
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) hM0 ((hb _ _).trans ?_)
    gcongr
    have hr : 0 ≤ ‖z.1 - z.2‖ := norm_nonneg _
    rcases le_total 1 ‖z.1 - z.2‖ with h | h
    · rw [min_eq_left h]; exact Real.one_le_rpow h hσ0
    · rw [min_eq_right h]
      exact Real.self_le_rpow_of_le_one hr h hσ1.le
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hq1 : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
    have h1 := slob_pow (d := d) hσ hp hpt hm
    set q := p.toReal
    obtain ⟨V, hV⟩ : ∃ V, V = volume (tsupport φ) := ⟨_, rfl⟩
    have hVt : V ≠ ⊤ := by rw [hV]; exact hφc.isCompact.measure_ne_top
    have hPhi : ∀ h : E d, Phi q (fun x => ((φ x : ℝ) : ℂ)) h ≤
        ENNReal.ofReal ((M * min 1 ‖h‖) ^ q) * (V + V) := by
      intro h
      have hS : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
      calc Phi q (fun x => ((φ x : ℝ) : ℂ)) h
          ≤ ∫⁻ x, ENNReal.ofReal ((M * min 1 ‖h‖) ^ q) *
              ((tsupport φ).indicator 1 (x + h) + (tsupport φ).indicator 1 x) := by
            refine lintegral_mono fun x => ?_
            simp only
            by_cases h2 : φ (x + h) = 0 ∧ φ x = 0
            · rw [h2.1, h2.2]; simp [ENNReal.zero_rpow_of_pos hq]
            · have h3 : (1:ℝ≥0∞) ≤ (tsupport φ).indicator 1 (x + h) + (tsupport φ).indicator 1 x := by
                rw [not_and_or] at h2
                rcases h2 with h2 | h2
                · rw [indicator_of_mem (subset_tsupport _ h2)]; exact le_self_add
                · rw [indicator_of_mem (subset_tsupport _ h2) (f := 1) (a := x)]; exact le_add_self
              refine le_trans ?_ (le_mul_of_one_le_right' h3)
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
              apply ENNReal.ofReal_le_ofReal
              refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
              have := hb (x + h) x
              simpa using this
        _ = _ := by
            have m1 : Measurable ((tsupport φ).indicator (1 : E d → ℝ≥0∞)) :=
              measurable_one.indicator hS
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
              lintegral_add_right_eq_self (fun x => (tsupport φ).indicator (1 : E d → ℝ≥0∞) x) h,
              lintegral_indicator_one hS, hV]
    have h2 : ∫⁻ h, Phi q (fun x => ((φ x : ℝ) : ℂ)) h * Ker d (σ * q) h ≤
        ENNReal.ofReal (M ^ q) * (V + V) *
          ∫⁻ h : E d, ENNReal.ofReal (‖h‖ ^ (-((d:ℝ) + σ * q)) * (min 1 ‖h‖) ^ q) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun h => ?_
      calc _ ≤ ENNReal.ofReal ((M * min 1 ‖h‖) ^ q) * (V + V) * Ker d (σ * q) h := by
            gcongr; exact hPhi h
        _ = _ := by
            have hm0 : 0 ≤ min 1 ‖h‖ := by positivity
            rw [Real.mul_rpow hM0 hm0, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity), Ker]
            ring
    have h3 : ∫⁻ h, Phi q (fun x => ((φ x : ℝ) : ℂ)) h * Ker d (σ * q) h < ⊤ := by
      refine h2.trans_lt (ENNReal.mul_lt_top (by finiteness) ?_)
      exact lt_top_iff_ne_top.2 (ker_const hd (by positivity) (by nlinarith))
    rw [← h1] at h3
    exact (ENNReal.rpow_lt_top_iff_of_pos hq).1 h3

lemma sobolev_smooth {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (m : ℕ) : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    sobolevNormAux σ p m (fun x => ((φ x : ℝ) : ℂ)) < ⊤ := by
  have hL : ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      eLpNorm (fun x => ((φ x : ℝ) : ℂ)) p volume < ⊤ := fun φ hφ hφc => by
    have hc : HasCompactSupport fun x => ((φ x : ℝ) : ℂ) :=
      hφc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (μ := volume) (p := p) hc).eLpNorm_lt_top
  induction m with
  | zero =>
    intro φ hφ hφc
    exact ENNReal.add_lt_top.2 ⟨hL φ hφ hφc, slob_smooth hd hσ0 hσ1 hp hφ hφc⟩
  | succ m ih =>
    intro φ hφ hφc
    refine ENNReal.add_lt_top.2 ⟨hL φ hφ hφc, ?_⟩
    refine (iInf₂_le _ (weakGrad_smooth hφ hφc)).trans_lt ?_
    refine ENNReal.sum_lt_top.2 fun i _ => ih _ ?_ ?_
    · exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · exact hφc.fderiv_apply ℝ _

/-! ### The counterexample `x_1 χ(x)` -/

/-- The box `(a, b) × (0, 1/(d+1))^{d-1}`. -/
def box {d : ℕ} (i0 : Fin d) (a b : ℝ) : Set (E d) :=
  {x | ∀ i, x i ∈ Ioo (if i = i0 then a else 0) (if i = i0 then b else 1 / ((d:ℝ) + 1))}

lemma box_eq {d : ℕ} (i0 : Fin d) (a b : ℝ) : box i0 a b =
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (univ.pi fun i => Ioo (if i = i0 then a else 0) (if i = i0 then b else 1 / ((d:ℝ) + 1))) := by
  ext x; simp [box]

lemma box_vol {d : ℕ} (i0 : Fin d) (a b : ℝ) :
    volume (box i0 a b) = ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / ((d:ℝ) + 1)) ^ (d - 1) := by
  rw [box_eq, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).measure_preimage_equiv,
    Real.volume_pi_Ioo, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  congr 1
  · simp
  · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (1 / ((d:ℝ) + 1)))]
    · simp
    · intro i hi
      simp [Finset.ne_of_mem_erase hi]

lemma box_meas {d : ℕ} (i0 : Fin d) (a b : ℝ) : MeasurableSet (box i0 a b) := by
  rw [box_eq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo)

lemma box_ball {d : ℕ} (i0 : Fin d) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) {x : E d}
    (hx : x ∈ box i0 a b) : x ∈ Metric.ball (0 : E d) 2 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h0 : x = ∑ j, x j • EuclideanSpace.single j (1:ℝ) := by
    ext i; simp [Pi.single_apply]
  have h1 : ‖x‖ ≤ ∑ j, |x j| := by
    conv_lhs => rw [h0]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul]; simp
  have h2 : ∑ j, |x j| ≤ ∑ j, ((if j = i0 then (1:ℝ) else 0) + 1 / ((d:ℝ) + 1)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hx j
    have hd : 0 < 1 / ((d:ℝ) + 1) := by positivity
    by_cases h : j = i0
    · simp only [h, ite_true, mem_Ioo] at hj ⊢
      have : |x i0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · simp only [h, ite_false, mem_Ioo] at hj ⊢
      rw [abs_of_pos hj.1]; linarith [hj.2]
  have h3 : ∑ j, ((if j = i0 then (1:ℝ) else 0) + 1 / ((d:ℝ) + 1)) < 2 := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (d:ℝ) * (1 / ((d:ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  linarith

lemma box_shift {d : ℕ} (i0 : Fin d) {s r : ℝ} (hr : r ∈ Icc (0:ℝ) s) {x : E d}
    (hx : x ∈ box i0 (-s) 0) : x + r • EuclideanSpace.single i0 (1:ℝ) ∈ box i0 (-s) s := by
  intro i
  have hi := hx i
  by_cases h : i = i0
  · subst h
    simp only [ite_true, mem_Ioo] at hi ⊢
    have e : (x + r • EuclideanSpace.single i (1:ℝ)) i = x i + r := by simp
    rw [e]
    constructor <;> linarith [hr.1, hr.2, hi.1, hi.2]
  · simp only [h, ite_false, mem_Ioo] at hi ⊢
    simpa [h] using hi

/-- A function that equals `sign x_1` near `0`. -/
def SignLike {d : ℕ} (i0 : Fin d) (G : E d → ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : E d) 2, (0 < x i0 → G x = 1) ∧ (x i0 < 0 → G x = -1)

lemma sign_jump {d : ℕ} {i0 : Fin d} {G : E d → ℂ} (hG : SignLike i0 G) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) {x : E d} (hx : x ∈ box i0 (-s) 0) :
    ‖G (x + s • EuclideanSpace.single i0 (1:ℝ)) - G x‖ₑ = 2 := by
  have h1 : x ∈ Metric.ball (0 : E d) 2 := box_ball i0 (by linarith [hs.2]) (by norm_num) hx
  have h2 := box_shift i0 (r := s) ⟨hs.1.le, le_rfl⟩ hx
  have h3 := box_ball i0 (by linarith [hs.2]) hs.2 h2
  have h4 := hx i0
  simp only [ite_true, mem_Ioo] at h4
  have h5 : 0 < (x + s • EuclideanSpace.single i0 (1:ℝ)) i0 := by
    simp; linarith
  rw [(hG _ h3).1 h5, (hG _ h1).2 h4.2, ← ofReal_norm]
  norm_num

lemma exists_counterexample {d : ℕ} (i0 : Fin d) : ∃ φ : E d → ℝ, ContDiff ℝ ∞ φ ∧
    HasCompactSupport φ ∧ SignLike i0 (phaseGrad (fun x => ((φ x : ℝ) : ℂ))
      (fun i x => ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) i0) := by
  let χ : ContDiffBump (0 : E d) := ⟨2, 3, by norm_num, by norm_num⟩
  have hpr : ContDiff ℝ ∞ fun x : E d => x i0 := by fun_prop
  refine ⟨fun x => x i0 * χ x, hpr.mul χ.contDiff, χ.hasCompactSupport.mul_left, ?_⟩
  intro x hx
  have h1 : (fun x : E d => x i0 * χ x) =ᶠ[nhds x] fun x => x i0 := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
    rw [hy]; simp
  have h2 : fderiv ℝ (fun x : E d => x i0 * χ x) x (EuclideanSpace.single i0 1) = 1 := by
    rw [h1.fderiv_eq]
    have : (fun x : E d => x i0) = fun x => EuclideanSpace.proj (𝕜 := ℝ) i0 x := rfl
    rw [this, ContinuousLinearMap.fderiv]; simp
  have h4 : x i0 * χ x = x i0 := h1.eq_of_nhds
  rw [phaseGrad_eq, h2]
  simp only [h4]
  constructor
  · intro h
    have h3 : ((x i0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp [abs_of_pos h, h3]
  · intro h
    have h3 : ((x i0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne
    simp [abs_of_neg h, h3]

/-- `sign`-like functions have no locally integrable weak gradient. -/
lemma sign_no_weakGrad {d : ℕ} {i0 : Fin d} {G : E d → ℂ} (hGm : Measurable G)
    (hG : SignLike i0 G) (g : Fin d → E d → ℂ) : ¬ IsWeakGrad G g := by
  intro hw0
  have hgm := fun i => (hw0.2 i).1.aestronglyMeasurable
  set g' : Fin d → E d → ℂ := fun i => (hgm i).mk (g i)
  have hg'm : ∀ i, Measurable (g' i) := fun i => (hgm i).stronglyMeasurable_mk.measurable
  have hw : IsWeakGrad G g' := weakGrad_congr hw0 (Filter.EventuallyEq.refl _ _)
    fun i => (hgm i).ae_eq_mk
  have hf := hg'm i0
  set e : E d := EuclideanSpace.single i0 (1:ℝ) with he
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (1 / ((d:ℝ) + 1)) ^ (d - 1) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact pow_ne_zero _ (by simp; positivity)
  -- the main inequality
  have key : ∀ s ∈ Ioc (0:ℝ) 1, 2 * c ≤ ∫⁻ x in box i0 (-s) s, ‖g' i0 x‖ₑ := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have h1 : ∀ᵐ x, ‖G (x + s • e) - G x‖ₑ ≤
        ENNReal.ofReal s * ∫⁻ r in Ioc (0:ℝ) 1, ‖g' i0 (x + r • (s • e))‖ₑ := by
      filter_upwards [transl_grad hGm hg'm hw (s • e)] with x hx
      rw [hx]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono fun r => le_of_eq ?_
      rw [Finset.sum_eq_single i0]
      · rw [eNorm_mul]
        congr 1
        rw [← ofReal_norm, Complex.norm_real, he]
        simp [abs_of_pos hs0]
      · intro b _ hb; simp [he, hb]
      · simp
    have h2 : ENNReal.ofReal s * (2 * c) ≤
        ENNReal.ofReal s * ∫⁻ x in box i0 (-s) s, ‖g' i0 x‖ₑ := by
      calc ENNReal.ofReal s * (2 * c) = ∫⁻ x in box i0 (-s) 0, 2 := by
            rw [setLIntegral_const, box_vol, ← hc]
            simp only [sub_neg_eq_add, zero_add]; ring
        _ ≤ ∫⁻ x in box i0 (-s) 0,
              ENNReal.ofReal s * ∫⁻ r in Ioc (0:ℝ) 1, ‖g' i0 (x + r • (s • e))‖ₑ := by
            refine setLIntegral_mono_ae' (box_meas _ _ _) ?_
            filter_upwards [h1] with x hx hxb
            exact (sign_jump hG hs hxb).symm.le.trans hx
        _ = ENNReal.ofReal s * ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ x in box i0 (-s) 0,
              ‖g' i0 (x + r • (s • e))‖ₑ := by
            have hm : Measurable fun x : E d => ∫⁻ r in Ioc (0:ℝ) 1, ‖g' i0 (x + r • (s • e))‖ₑ :=
              Measurable.lintegral_prod_right'
                (f := fun z : E d × ℝ => ‖g' i0 (z.1 + z.2 • (s • e))‖ₑ) (by fun_prop)
            rw [lintegral_const_mul _ hm]
            congr 1
            exact lintegral_lintegral_swap (by fun_prop)
        _ ≤ ENNReal.ofReal s * ∫⁻ r in Ioc (0:ℝ) 1, ∫⁻ x in box i0 (-s) s, ‖g' i0 x‖ₑ := by
            gcongr ENNReal.ofReal s * ?_
            refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
            rw [← lintegral_indicator (box_meas _ _ _), ← lintegral_indicator (box_meas _ _ _),
              ← lintegral_add_right_eq_self
                ((box i0 (-s) s).indicator fun x => ‖g' i0 x‖ₑ) (r • (s • e))]
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ box i0 (-s) 0
            · have hx2 : x + r • (s • e) ∈ box i0 (-s) s := by
                rw [smul_smul]
                exact box_shift i0 ⟨by have := hr.1; positivity,
                  mul_le_of_le_one_left hs0.le hr.2⟩ hx
              simp only [indicator_of_mem hx, indicator_of_mem hx2]; exact le_rfl
            · simp only [indicator_of_notMem hx]; exact bot_le
        _ = _ := by simp
    exact (ENNReal.mul_le_mul_iff_right (by simp [hs0]) ENNReal.ofReal_ne_top).1 h2
  -- absolute continuity of the integral
  set F : E d → ℝ≥0∞ := (Metric.closedBall (0 : E d) 2).indicator fun x => ‖g' i0 x‖ₑ with hF
  have hFi : ∫⁻ x, F x ≠ ⊤ := by
    rw [hF, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    exact ((hw.2 i0).1.integrableOn_isCompact (isCompact_closedBall _ _)).2.ne
  have hlim : Filter.Tendsto (fun n : ℕ => ∫⁻ x in box i0 (-(1 / ((n:ℝ) + 1))) (1 / ((n:ℝ) + 1)), F x)
      Filter.atTop (nhds 0) := by
    refine tendsto_setLIntegral_zero hFi ?_
    simp_rw [Function.comp_def, box_vol, ← hc]
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1) - -(1 / ((n:ℝ) + 1))) Filter.atTop
        (nhds 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using this.sub this.neg
    have h2 := (ENNReal.tendsto_ofReal h1)
    rw [ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := c) h2 (Or.inr (by rw [hc]; finiteness))
    simpa using h3
  have hge : ∀ n : ℕ, 2 * c ≤ ∫⁻ x in box i0 (-(1 / ((n:ℝ) + 1))) (1 / ((n:ℝ) + 1)), F x := by
    intro n
    have hn : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := by positivity
      linarith
    refine (key _ ⟨by positivity, hn⟩).trans ?_
    refine setLIntegral_mono' (box_meas _ _ _) fun x hx => ?_
    have := box_ball i0 (by linarith) hn hx
    rw [hF, indicator_of_mem (Metric.ball_subset_closedBall this)]
  have := ge_of_tendsto' hlim hge
  simp [hc0] at this

/-- `sign`-like functions have infinite Slobodeckij seminorm if `p < ∞` and `σ p ≥ 1`. -/
lemma sign_slob_top {d : ℕ} (hd : 1 ≤ d) {i0 : Fin d} {G : E d → ℂ} (hGm : Measurable G)
    (hG : SignLike i0 G) {σ : ℝ} (hσ : 0 < σ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hσp : 1 / p.toReal ≤ σ) : slobodeckij σ p G = ⊤ := by
  by_contra hne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hq1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have h1 := slob_pow (d := d) hσ hp hpt hGm
  set q := p.toReal
  have hT : 1 ≤ σ * q := by rwa [div_le_iff₀ hq] at hσp
  obtain ⟨C, hC, H⟩ := slice hd (p := q) (T := σ * q) hq1 (by linarith)
  have h2 := H (EuclideanSpace.single i0 1) G (by simp) hGm
  rw [← h1] at h2
  have h3 : C * slobodeckij σ p G ^ q ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg hq.le hne)
  apply h3
  rw [eq_top_iff]
  refine le_trans ?_ h2
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (1 / ((d:ℝ) + 1)) ^ (d - 1) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact pow_ne_zero _ (by simp; positivity)
  have hdiv : ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (s ^ (-(σ * q))) = ⊤ := by
    by_contra h
    have hI : IntegrableOn (fun s : ℝ => s ^ (-(σ * q))) (Ioo 0 1) := by
      refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 h
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact Real.rpow_nonneg hs.1.le _
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hI
    linarith
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc (⊤ : ℝ≥0∞) = 2 ^ q * c * ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (s ^ (-(σ * q))) := by
        rw [hdiv, ENNReal.mul_top]
        exact mul_ne_zero (by simp) hc0
    _ = ∫⁻ s in Ioo (0:ℝ) 1, 2 ^ q * c * ENNReal.ofReal (s ^ (-(σ * q))) := by
        rw [lintegral_const_mul _ (by fun_prop)]
    _ ≤ ∫⁻ s in Ioo (0:ℝ) 1, ∫⁻ x, ‖G (x + s • EuclideanSpace.single i0 (1:ℝ)) - G x‖ₑ ^ q *
          ENNReal.ofReal (s ^ (-1 - σ * q)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have e : ENNReal.ofReal (s ^ (-(σ * q))) =
            ENNReal.ofReal s * ENNReal.ofReal (s ^ (-1 - σ * q)) := by
          rw [← ENNReal.ofReal_mul hs.1.le]
          congr 1
          nth_rewrite 2 [← Real.rpow_one s]
          rw [← Real.rpow_add hs.1]; congr 1; ring
        calc _ = ∫⁻ x in box i0 (-s) 0, 2 ^ q * ENNReal.ofReal (s ^ (-1 - σ * q)) := by
              rw [setLIntegral_const, box_vol, ← hc, e]
              simp only [sub_neg_eq_add, zero_add]; ring
          _ ≤ ∫⁻ x in box i0 (-s) 0, ‖G (x + s • EuclideanSpace.single i0 (1:ℝ)) - G x‖ₑ ^ q *
                ENNReal.ofReal (s ^ (-1 - σ * q)) := by
              refine setLIntegral_mono' (box_meas _ _ _) fun x hx => ?_
              rw [sign_jump hG ⟨hs.1, hs.2.le⟩ hx]
          _ ≤ _ := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

/-- `sign`-like functions are not Hölder continuous. -/
lemma sign_holder_top {d : ℕ} {i0 : Fin d} {G : E d → ℂ} (hGm : Measurable G)
    (hG : SignLike i0 G) {σ : ℝ} (hσ : 0 < σ) : slobodeckij σ ⊤ G = ⊤ := by
  by_contra hne
  rw [slobodeckij, ite_eq_right hσ.ne', eLpNorm_exponent_top (slob_meas _ hGm).aestronglyMeasurable]
    at hne
  simp only [ENNReal.toReal_top, div_zero, zero_add] at hne
  set F : E d × E d → ℝ := fun z => ‖G z.1 - G z.2‖ / ‖z.1 - z.2‖ ^ σ with hF
  have hae := ae_le_eLpNormEssSup (f := F) (μ := (volume : Measure (E d)).prod volume)
  obtain ⟨N, hN⟩ : ∃ N, N = (eLpNormEssSup F (volume.prod volume)).toReal := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact ENNReal.toReal_nonneg
  have hae2 : ∀ᵐ z ∂((volume : Measure (E d)).prod volume), F z ≤ N := by
    filter_upwards [hae] with z hz
    have h1 := ENNReal.toReal_mono hne hz
    rw [← hN] at h1
    simpa [abs_of_nonneg (show 0 ≤ F z by simp only [hF]; positivity)] using h1
  set U : Set (E d × E d) := {z | z.1 ∈ Metric.ball 0 2 ∧ z.2 ∈ Metric.ball 0 2 ∧ z.1 i0 < 0 ∧
    0 < z.2 i0 ∧ N * ‖z.1 - z.2‖ ^ σ < 2} with hU
  have hUo : IsOpen U := by
    have hc : Continuous fun z : E d × E d => N * ‖z.1 - z.2‖ ^ σ :=
      continuous_const.mul ((by fun_prop : Continuous fun z : E d × E d => ‖z.1 - z.2‖).rpow_const
        fun _ => Or.inr hσ.le)
    have hc1 : Continuous fun z : E d × E d => z.1 i0 := by fun_prop
    have hc2 : Continuous fun z : E d × E d => z.2 i0 := by fun_prop
    have hb : IsOpen (Metric.ball (0 : E d) 2) := Metric.isOpen_ball
    have o1 : IsOpen {z : E d × E d | z.1 ∈ Metric.ball (0 : E d) 2} := hb.preimage continuous_fst
    have o2 : IsOpen {z : E d × E d | z.2 ∈ Metric.ball (0 : E d) 2} := hb.preimage continuous_snd
    have o3 : IsOpen {z : E d × E d | z.1 i0 < 0} := isOpen_lt hc1 continuous_const
    have o4 : IsOpen {z : E d × E d | 0 < z.2 i0} := isOpen_lt continuous_const hc2
    have o5 : IsOpen {z : E d × E d | N * ‖z.1 - z.2‖ ^ σ < 2} := isOpen_lt hc continuous_const
    exact o1.inter (o2.inter (o3.inter (o4.inter o5)))
  have hne : U.Nonempty := by
    have hlim : Filter.Tendsto (fun η : ℝ => N * (2 * η) ^ σ) (nhds 0) (nhds 0) := by
      have : Continuous fun η : ℝ => N * (2 * η) ^ σ :=
        continuous_const.mul ((by fun_prop : Continuous fun η : ℝ => 2 * η).rpow_const
          fun _ => Or.inr hσ.le)
      simpa [Real.zero_rpow hσ.ne'] using this.tendsto 0
    have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2))).and
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    have h3 : 0 < η := h3
    refine ⟨(-(η • EuclideanSpace.single i0 (1:ℝ)), η • EuclideanSpace.single i0 (1:ℝ)), ?_⟩
    have hn : ‖η • EuclideanSpace.single i0 (1:ℝ)‖ = η := by
      rw [norm_smul]; simp [abs_of_pos h3]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, norm_neg]; rw [hn]; linarith
    · simp only [Metric.mem_ball, dist_zero_right]; rw [hn]; linarith
    · simpa using h3
    · simpa using h3
    · have : ‖-(η • EuclideanSpace.single i0 (1:ℝ)) - η • EuclideanSpace.single i0 (1:ℝ)‖ =
          2 * η := by
        rw [← neg_add', norm_neg, ← two_smul ℝ, norm_smul, hn]; simp
      simp only [this]; exact h1
  have hpos := hUo.measure_pos ((volume : Measure (E d)).prod volume) hne
  have hsub : U ⊆ {z | ¬ F z ≤ N} := by
    rintro z ⟨h1, h2, h3, h4, h5⟩
    simp only [mem_ofPred_eq, not_le, hF]
    have hr : 0 < ‖z.1 - z.2‖ := by
      rw [norm_pos_iff]
      intro h
      have : z.1 = z.2 := sub_eq_zero.1 h
      rw [this] at h3; linarith
    rw [(hG _ h1).2 h3, (hG _ h2).1 h4, lt_div_iff₀ (by positivity)]
    refine h5.trans_le ?_
    norm_num
  have := measure_mono_null hsub (ae_iff.1 hae2)
  exact hpos.ne' this

theorem necessity {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs1 : 1 ≤ s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : PhaseGradBounded d s p) : (p ≠ ⊤ ∧ s < 1 + 1 / p.toReal) ∨ s = 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hτ : 0 < s - 1 := by
    have := lt_of_le_of_ne hs1 (Ne.symm hc2); linarith
  set i0 : Fin d := ⟨0, hd⟩
  obtain ⟨φ, hφ, hφc, hG⟩ := exists_counterexample i0
  obtain ⟨C, hC⟩ := h
  have hw := weakGrad_smooth hφ hφc
  have hfin : sobolevNorm s p (fun x => ((φ x : ℝ) : ℂ)) < ⊤ :=
    sobolev_smooth hd (Int.fract_nonneg _) (Int.fract_lt_one _) hp _ φ hφ hφc
  have hbd := (hC _ _ hw hfin).trans_lt (ENNReal.mul_lt_top (by simp) hfin)
  have hG0 := ENNReal.sum_lt_top.1 hbd i0 (Finset.mem_univ _)
  set G := phaseGrad (fun x => ((φ x : ℝ) : ℂ))
      (fun i x => ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) i0
  have hGm : Measurable G := by
    refine phaseGrad_meas ?_ ?_ i0
    · exact (Complex.continuous_ofReal.comp hφ.continuous).measurable
    · intro i
      exact (Complex.continuous_ofReal.comp
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).measurable
  unfold sobolevNorm at hG0
  rcases Nat.eq_zero_or_pos ⌊s - 1⌋₊ with h0 | h0
  · have hlt : s - 1 < 1 := Nat.floor_eq_zero.1 h0
    rw [h0, Int.fract_eq_self.2 ⟨hτ.le, hlt⟩] at hG0
    have h2 := (ENNReal.add_lt_top.1 hG0).2
    by_cases hpt : p = ⊤
    · subst hpt
      rw [sign_holder_top hGm hG hτ] at h2; exact lt_irrefl _ h2
    · rw [sign_slob_top hd hGm hG hτ hp hpt (by linarith [hc1 hpt])] at h2
      exact lt_irrefl _ h2
  · obtain ⟨m, hm⟩ : ∃ m, ⌊s - 1⌋₊ = m + 1 := ⟨⌊s - 1⌋₊ - 1, by omega⟩
    rw [hm] at hG0
    have h2 := (ENNReal.add_lt_top.1 hG0).2
    obtain ⟨g', h3⟩ := iInf_lt_iff.1 h2
    obtain ⟨hg', _⟩ := iInf_lt_iff.1 h3
    exact sign_no_weakGrad hGm hG g' hg'

/-- Answer to Problem 1 of arXiv:2610.35584 (Hientzsch, Scandone, Wegner), which asks for the
optimal range of `d ≥ 1`, `s ≥ 1` and `p ∈ [1,∞]` such that the phase-corrected gradient
`ψ ↦ conj ψ ∇ψ / |ψ|` is bounded from `W^{s,p}(ℝ^d; ℂ)` into `W^{s-1,p}(ℝ^d; ℂ^d)`: it is
bounded if and only if `p < ∞` and `s < 1 + 1/p`, or `p = ∞` and `s = 1`. (For `p = 2` this is
the boundedness part of Theorem 1.1 of the paper.) -/
def Statement : Prop :=
  ∀ (d : ℕ) (s : ℝ) (p : ℝ≥0∞), 1 ≤ d → 1 ≤ s → 1 ≤ p →
    (PhaseGradBounded d s p ↔ (p ≠ ⊤ ∧ s < 1 + 1 / p.toReal) ∨ (p = ⊤ ∧ s = 1))

theorem solution : Statement := by
  intro d s p hd hs hp
  constructor
  · intro h
    rcases necessity hd hs hp h with h1 | h1
    · exact Or.inl h1
    · by_cases hpt : p = ⊤
      · exact Or.inr ⟨hpt, h1⟩
      · have : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
        exact Or.inl ⟨hpt, by rw [h1]; linarith [show 0 < 1 / p.toReal by positivity]⟩
  · rintro (h | h)
    · exact sufficiency hd hs hp (Or.inl h)
    · exact sufficiency hd hs hp (Or.inr h.2)

end Swarm
