import FormalConjectures.Wikipedia.BochnerRieszConjecture

/-! Conditional bridge: the statement `bochner_riesz` of the OpenAI Lean development
(`OAI.Analysis.Fourier.LocalSmoothing.Comparator.bochner_riesz`), copied below as the
proposition `OAIBochnerRiesz`, implies both open statements of the file. -/

namespace Swarm
open MeasureTheory
open scoped RealInnerProductSpace ENNReal FourierTransform

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

def bochnerRieszSymbol {n : ℕ} (δ R : ℝ) (ξ : Space n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

def bochnerRiesz {n : ℕ} (δ R : ℝ) (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ bochnerRieszSymbol δ R ξ • angularFourier f ξ)

/-- The statement proved in the OpenAI development. -/
def OAIBochnerRiesz : Prop :=
    ∀ n : ℕ, 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
      max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (bochnerRiesz δ R f) p ∧
        eLpNorm (bochnerRiesz δ R f) p volume ≤
          ENNReal.ofReal C * eLpNorm f p volume

lemma symbol_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : Space n) :
    ((bochnerRieszSymbol δ (2 * Real.pi) ((2 * Real.pi) • ξ) : ℝ) : ℂ)
      = BochnerRiesz.bochnerRieszSymbol δ ξ := by
  have h2 : (0:ℝ) < 2 * Real.pi := by positivity
  have hn : ‖(2 * Real.pi) • ξ‖ / (2 * Real.pi) = ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg h2.le]; field_simp
  unfold bochnerRieszSymbol BochnerRiesz.bochnerRieszSymbol
  rw [hn]
  split_ifs with h
  · rw [max_eq_left]
    nlinarith [norm_nonneg ξ]
  · rw [max_eq_right (by nlinarith [norm_nonneg ξ]), Real.zero_rpow hδ.ne']
    simp

lemma fourier_eq {n : ℕ} (f : SchwartzMap (Space n) ℂ) (ξ : Space n) :
    angularFourier f ((2 * Real.pi) • ξ) = 𝓕 f ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  unfold angularFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, inner_smul_right]
  congr 2
  push_cast
  ring

lemma mean_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) :
    bochnerRiesz δ (2 * Real.pi) f = BochnerRiesz.bochnerRieszMean δ f := by
  have h2 : (0:ℝ) < 2 * Real.pi := by positivity
  funext x
  unfold bochnerRiesz angularInverse BochnerRiesz.bochnerRieszMean
  have key := Measure.integral_comp_smul (volume : Measure (Space n))
    (fun ξ : Space n => Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      (bochnerRieszSymbol δ (2 * Real.pi) ξ • angularFourier f ξ)) (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at key
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Complex.real_smul]
  rw [symbol_eq hδ, fourier_eq, inner_smul_right, mul_comm, mul_comm (𝓕 f ξ)]
  congr 2
  push_cast
  ring

lemma bridge (H : OAIBochnerRiesz) {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} {p : NNReal} (hp : 1 < p)
    (hδ : δ > max (n * |1/2 - 1/(p:ℝ)| - 1/2) 0) :
    ∃ C : NNReal, C > 0 ∧ ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (BochnerRiesz.bochnerRieszMean δ f) p ≤ C * eLpNorm f p := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  have hq : ((p : ℝ≥0∞)⁻¹).toReal = 1 / (p : ℝ) := by simp
  obtain ⟨C, hC, h⟩ := H n hn p (by exact_mod_cast hp.le) δ (by
    rw [hq, abs_sub_comm]; exact hδ)
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC, fun f => ?_⟩
  have := (h (2 * Real.pi) (by positivity) f).2
  rw [mean_eq hδ0] at this
  exact this

theorem conditional_four (H : OAIBochnerRiesz) :
    type_of% @BochnerRiesz.bochner_riesz_conjecture := by
  intro n δ p hp hn hδ
  exact bridge H (by omega) hp hδ

theorem conditional_three (H : OAIBochnerRiesz) :
    type_of% @BochnerRiesz.bochner_riesz_conjecture₃ := by
  intro δ p hp hδ
  exact bridge H (by norm_num) hp (by exact_mod_cast hδ)

end
end Swarm
