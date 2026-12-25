import Mathlib

set_option linter.all false
set_option linter.deprecated false

namespace Swarm

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

lemma add_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow a b hp).trans ?_
  gcongr
  · norm_num
  · linarith

lemma enorm_rpow_le {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {p c : ℝ}
    (hp : 1 ≤ p) (hc : 0 ≤ c) {a : V} {b : W} (h : ‖a‖ ≤ c * ‖b‖) :
    ‖a‖ₑ ^ p ≤ ENNReal.ofReal c ^ p * ‖b‖ₑ ^ p := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

/-- Slab lemma: the set where an affine function is small has small measure. -/
lemma slab (l : X →L[ℝ] ℂ) (hl : l ≠ 0) (c : ℂ) (τ L : ℝ) (hτ : 0 < τ) (M : ℕ)
    (hM : 5 * M * τ ≤ L) :
    (M : ℝ≥0∞) * μ {h | ‖h‖ < L ∧ ‖c + l h‖ ≤ τ * ‖l‖} ≤ μ (ball 0 (2 * L)) := by
  set S := {h | ‖h‖ < L ∧ ‖c + l h‖ ≤ τ * ‖l‖} with hS
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl
  obtain ⟨u, hu1, hu2⟩ := l.exists_lt_apply_of_lt_opNorm (half_lt_self hlpos)
  have hSm : MeasurableSet S := by
    rw [hS, Set.setOf_and]
    apply MeasurableSet.inter
    · exact (isOpen_lt continuous_norm continuous_const).measurableSet
    · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  let T : ℕ → Set X := fun j => (fun h => h + (-((5 * τ * j) • u))) ⁻¹' S
  have hT : ∀ j, μ (T j) = μ S := fun j => measure_preimage_add_right μ _ S
  have hTm : ∀ j, MeasurableSet (T j) := fun j => hSm.preimage (by fun_prop)
  have hdis : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro h hi hj
    have h1 := hi.2
    have h2 := hj.2
    have h3 : ‖((5 * τ * (i - j) : ℝ)) • l u‖ ≤ 2 * (τ * ‖l‖) := by
      have : ((5 * τ * (i - j) : ℝ)) • l u =
          (c + l (h + (-((5 * τ * j) • u)))) - (c + l (h + (-((5 * τ * i) • u)))) := by
        simp only [map_add, map_neg, map_smul]
        module
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 5 * τ)] at h3
    have h4 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h5 : 5 * τ * (‖l‖ / 2) ≤ 5 * τ * |(i : ℝ) - j| * ‖l u‖ := by
      have : 5 * τ * 1 * (‖l‖ / 2) ≤ 5 * τ * |(i : ℝ) - j| * ‖l u‖ := by gcongr
      linarith
    nlinarith [mul_pos hτ hlpos]
  have hsub : (⋃ j ∈ Finset.range M, T j) ⊆ ball 0 (2 * L) := by
    intro h hh
    simp only [Set.mem_iUnion, Finset.mem_range] at hh
    obtain ⟨j, hj, hh⟩ := hh
    have h1 : ‖h + (-((5 * τ * j) • u))‖ < L := hh.1
    have h2 : ‖(5 * τ * j) • u‖ ≤ 5 * τ * j := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hu1.le
    have h3 : 5 * τ * (j : ℝ) ≤ 5 * τ * M := by
      have : (j : ℝ) ≤ M := by exact_mod_cast hj.le
      gcongr
    rw [mem_ball_zero_iff]
    calc ‖h‖ = ‖(h + (-((5 * τ * j) • u))) + (5 * τ * j) • u‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < 2 * L := by nlinarith
  calc (M : ℝ≥0∞) * μ S = ∑ j ∈ Finset.range M, μ (T j) := by simp [hT]
    _ = μ (⋃ j ∈ Finset.range M, T j) := (measure_biUnion_finset hdis fun j _ => hTm j).symm
    _ ≤ _ := measure_mono hsub

variable (p : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ)

/-- `L^p` modulus of continuity. -/
noncomputable def modN {V : Type*} [NormedAddCommGroup V] (f : X → V) (h : X) : ℝ≥0∞ :=
  ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p ∂μ

/-- Sublevel mass. -/
noncomputable def massU (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, {x | ‖ψ x‖ ≤ u * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x ∂μ

/-- First order remainder estimate. -/
def Rem : Prop := ∀ h, ∀ᵐ x ∂μ, ‖ψ (x + h) - ψ x - G x h‖ₑ ≤
    ‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ

/-- Oscillation at scale `r`. -/
noncomputable def osc (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ h in ball 0 r, modN μ p G h ∂μ) +
    ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 r, modN μ p G (s • h) ∂μ

variable {p ψ G}

lemma measurable_modN {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {f : X → V} (hf : Measurable f) : Measurable (modN μ p f) := by
  unfold modN
  apply Measurable.lintegral_prod_right'
    (f := fun z : X × X => ‖f (z.2 + z.1) - f z.2‖ₑ ^ p)
  fun_prop

lemma jensen01 (hp : 1 ≤ p) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Icc (0 : ℝ) 1, f s) ^ p ≤ ∫⁻ s in Icc (0 : ℝ) 1, f s ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  have hq := Real.HolderConjugate.conjExponent hp1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (0 : ℝ) 1)) hq
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
  calc _ ≤ ((∫⁻ s in Icc (0 : ℝ) 1, f s ^ p) ^ (1 / p)) ^ p := by gcongr
    _ = _ := by rw [← ENNReal.rpow_mul]; field_simp; simp

lemma rem_le (hp : 1 ≤ p) (hG : Measurable G) (hR : Rem μ ψ G) (r : ℝ) :
    ∫⁻ h in ball 0 r, ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ ∂μ ≤
      ENNReal.ofReal r ^ p * ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 r, modN μ p G (s • h) ∂μ := by
  have hm : Measurable fun z : (ℝ × X) × X => ‖G (z.2 + z.1.1 • z.1.2) - G z.2‖ₑ ^ p := by
    fun_prop
  calc _ ≤ ∫⁻ h in ball 0 r, (ENNReal.ofReal r ^ p *
        ∫⁻ s in Icc (0 : ℝ) 1, modN μ p G (s • h)) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
        have hh' : ‖h‖ₑ ≤ ENNReal.ofReal r := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hh).le
        calc _ ≤ ∫⁻ x, (ENNReal.ofReal r ^ p *
              ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ ^ p) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hR h] with x hx
              calc _ ≤ (ENNReal.ofReal r * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ) ^ p := by
                    gcongr
                    exact hx.trans (by gcongr)
                _ = ENNReal.ofReal r ^ p *
                      (∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ) ^ p :=
                    ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
                _ ≤ _ := by
                    refine mul_le_mul_right ?_ _
                    exact jensen01 (f := fun s => ‖G (x + s • h) - G x‖ₑ) hp (by fun_prop)
          _ = _ := by
              rw [lintegral_const_mul]
              · rw [lintegral_lintegral_swap]
                · rfl
                · have h5 : Measurable fun z : ℝ × X => ‖G (z.2 + z.1 • h) - G z.2‖ₑ ^ p := by
                    fun_prop
                  exact h5.comp_aemeasurable (f := fun z : X × ℝ => (z.2, z.1)) (by fun_prop)
              · apply Measurable.lintegral_prod_right'
                  (f := fun z : X × ℝ => ‖G (z.1 + z.2 • h) - G z.1‖ₑ ^ p)
                fun_prop
    _ = _ := by
        have h2 : Measurable fun z : X × ℝ => modN μ p G (z.2 • z.1) :=
          (measurable_modN μ hG).comp (by fun_prop)
        rw [lintegral_const_mul]
        · rw [lintegral_lintegral_swap]
          exact h2.aemeasurable
        · exact Measurable.lintegral_prod_right' (f := fun z : X × ℝ => modN μ p G (z.2 • z.1)) h2

/-- The recursion (A). -/
lemma recursion (hp : 1 ≤ p) (hψ : Measurable ψ) (hG : Measurable G) (hR : Rem μ ψ G)
    (u Λ : ℝ) (hu : 0 < u) (hΛ : 3 ≤ Λ) (M : ℕ) (hM0 : M ≠ 0) (hM : 15 * M ≤ Λ) :
    μ (ball 0 (Λ * u)) * massU μ p ψ G u ≤
      (2 ^ p + (2 * ENNReal.ofReal Λ) ^ p) * osc μ p G (Λ * u) +
      2 ^ p * (μ (ball 0 (2 * (Λ * u))) / M) * massU μ p ψ G (2 * Λ * u) := by
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have hEm : ∀ v : ℝ, MeasurableSet {x | ‖ψ x‖ ≤ v * ‖G x‖} := fun v =>
    measurableSet_le (by fun_prop) (by fun_prop)
  have hgm : ∀ v : ℝ, Measurable ({x | ‖ψ x‖ ≤ v * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p)) :=
    fun v => Measurable.indicator (by fun_prop) (hEm v)
  set L := Λ * u with hL
  have hLpos : 0 < L := by positivity
  let S : X → Set X := fun x => {h | ‖h‖ < L ∧ ‖ψ x + G x h‖ ≤ (3 * u) * ‖G x‖}
  let I : X → ℝ≥0∞ := {x | ‖ψ x‖ ≤ (2 * Λ * u) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p)
  have key : ∀ h ∈ ball (0 : X) L, ∀ x,
      {x | ‖ψ x‖ ≤ u * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) (x + h) ≤
        2 ^ p * ‖G (x + h) - G x‖ₑ ^ p +
        ENNReal.ofReal (2 / u) ^ p * ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p +
        2 ^ p * (I x * (S x).indicator 1 h) := by
    intro h hh x
    have hh' : ‖h‖ < L := mem_ball_zero_iff.1 hh
    by_cases hx : ‖ψ (x + h)‖ ≤ u * ‖G (x + h)‖
    swap
    · rw [Set.indicator_of_notMem (by exact hx)]; exact zero_le
    rw [Set.indicator_of_mem (by exact hx)]
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    by_cases h1 : ‖G (x + h)‖ ≤ 2 * ‖G (x + h) - G x‖
    · refine le_trans ?_ (le_trans le_self_add le_self_add)
      rw [e2]
      exact enorm_rpow_le hp (by norm_num) h1
    have h2 : ‖G (x + h)‖ ≤ 2 * ‖G x‖ := by
      have := norm_sub_norm_le (G (x + h)) (G x)
      push Not at h1
      linarith
    by_cases h3 : u * ‖G x‖ ≤ ‖ψ (x + h) - ψ x - G x h‖
    · refine le_trans ?_ (le_trans le_add_self le_self_add)
      refine enorm_rpow_le hp (by positivity) (h2.trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hu]
      linarith
    push Not at h3
    have h4 : ‖ψ x + G x h‖ ≤ (3 * u) * ‖G x‖ := by
      calc ‖ψ x + G x h‖ = ‖ψ (x + h) - (ψ (x + h) - ψ x - G x h)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ u * (2 * ‖G x‖) + u * ‖G x‖ := by
          have : u * ‖G (x + h)‖ ≤ u * (2 * ‖G x‖) := by gcongr
          linarith
        _ = _ := by ring
    have h5 : ‖ψ x‖ ≤ (2 * Λ * u) * ‖G x‖ := by
      have h6 : ‖G x h‖ ≤ ‖G x‖ * L := ((G x).le_opNorm h).trans (by gcongr)
      have h7 : ‖ψ x‖ ≤ ‖ψ x + G x h‖ + ‖G x h‖ := by
        simpa using norm_sub_le (ψ x + G x h) (G x h)
      have h8 : 3 * u * ‖G x‖ ≤ Λ * u * ‖G x‖ := by gcongr
      rw [hL] at h6
      linarith
    refine le_trans ?_ le_add_self
    have hI : I x = ‖G x‖ₑ ^ p := Set.indicator_of_mem (by exact h5) _
    have hS : (S x).indicator (1 : X → ℝ≥0∞) h = 1 := Set.indicator_of_mem (show h ∈ S x from ⟨hh', h4⟩) _
    rw [hI, hS, mul_one, e2]
    exact enorm_rpow_le hp (by norm_num) h2
  have hSm2 : MeasurableSet {z : X × X | z.1 ∈ S z.2} := by
    have : {z : X × X | z.1 ∈ S z.2} = {z : X × X | ‖z.1‖ < L} ∩
        {z : X × X | ‖ψ z.2 + G z.2 z.1‖ ≤ (3 * u) * ‖G z.2‖} := rfl
    rw [this]
    apply MeasurableSet.inter
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · have : Measurable fun z : X × X => G z.2 z.1 :=
        ContinuousLinearMap.measurable_apply₂.comp
          ((hG.comp measurable_snd).prodMk measurable_fst)
      exact measurableSet_le ((hψ.comp measurable_snd).add this).norm (by fun_prop)
  have hSx : ∀ x, MeasurableSet (S x) := fun x =>
    hSm2.preimage (f := fun h : X => (h, x)) (by fun_prop)
  have hslab : ∀ x, I x * μ (S x) ≤ I x * (μ (ball 0 (2 * L)) / M) := by
    intro x
    by_cases hx : G x = 0
    · have : I x = 0 := by
        refine Set.indicator_apply_eq_zero.2 fun _ => ?_
        have h0 : ‖G x‖ₑ = 0 := by rw [hx]; exact enorm_zero (E := X →L[ℝ] ℂ)
        change ‖G x‖ₑ ^ p = 0
        rw [h0, ENNReal.zero_rpow_of_pos (show 0 < p by linarith)]
      simp [this]
    · gcongr
      rw [ENNReal.le_div_iff_mul_le (by left; exact_mod_cast hM0) (by left; simp), mul_comm]
      refine slab μ (G x) hx (ψ x) (3 * u) L (by positivity) M ?_
      calc 5 * (M : ℝ) * (3 * u) = 15 * M * u := by ring
        _ ≤ _ := by rw [hL]; gcongr
  have m1 : Measurable fun z : X × X => ‖G (z.2 + z.1) - G z.2‖ₑ ^ p := by fun_prop
  have m2 : Measurable fun z : X × X => ‖ψ (z.2 + z.1) - ψ z.2 - G z.2 z.1‖ₑ ^ p := by
    have : Measurable fun z : X × X => G z.2 z.1 :=
      ContinuousLinearMap.measurable_apply₂.comp ((hG.comp measurable_snd).prodMk measurable_fst)
    exact ((((hψ.comp (by fun_prop)).sub (hψ.comp measurable_snd)).sub this).enorm).pow_const _
  have m3 : Measurable fun z : X × X => I z.2 * (S z.2).indicator (1 : X → ℝ≥0∞) z.1 := by
    refine ((hgm _).comp measurable_snd).mul ?_
    have : (fun z : X × X => (S z.2).indicator (1 : X → ℝ≥0∞) z.1) =
        {z : X × X | z.1 ∈ S z.2}.indicator 1 := by
      ext z; simp [Set.indicator_apply]
    rw [this]
    exact measurable_one.indicator hSm2
  calc μ (ball 0 L) * massU μ p ψ G u
      = ∫⁻ h in ball 0 L, ∫⁻ x, {x | ‖ψ x‖ ≤ u * ‖G x‖}.indicator
          (fun x => ‖G x‖ₑ ^ p) (x + h) ∂μ ∂μ := by
        have : ∀ h, ∫⁻ x, {x | ‖ψ x‖ ≤ u * ‖G x‖}.indicator
          (fun x => ‖G x‖ₑ ^ p) (x + h) ∂μ = massU μ p ψ G u := fun h =>
          lintegral_add_right_eq_self _ h
        simp only [this, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        rw [mul_comm]
    _ ≤ ∫⁻ h in ball 0 L, ((2 ^ p * modN μ p G h +
          ENNReal.ofReal (2 / u) ^ p * ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ) +
          2 ^ p * ∫⁻ x, I x * (S x).indicator 1 h ∂μ) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
        refine (lintegral_mono (key h hh)).trans ?_
        have a1 : Measurable fun x => ‖G (x + h) - G x‖ₑ ^ p :=
          m1.comp (f := fun x => (h, x)) (by fun_prop)
        have a2 : Measurable fun x => ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p :=
          m2.comp (f := fun x => (h, x)) (by fun_prop)
        have a3 : Measurable fun x => I x * (S x).indicator (1 : X → ℝ≥0∞) h :=
          m3.comp (f := fun x => (h, x)) (by fun_prop)
        rw [lintegral_add_right _ (a3.const_mul _),
          lintegral_add_right _ (a2.const_mul _), lintegral_const_mul _ a1, lintegral_const_mul _ a2,
          lintegral_const_mul _ a3]
        rfl
    _ = 2 ^ p * (∫⁻ h in ball 0 L, modN μ p G h ∂μ) +
          ENNReal.ofReal (2 / u) ^ p *
            (∫⁻ h in ball 0 L, ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ ∂μ) +
          2 ^ p * ∫⁻ h in ball 0 L, ∫⁻ x, I x * (S x).indicator 1 h ∂μ ∂μ := by
        have b1 := measurable_modN (p := p) μ hG
        have b2 : Measurable fun h => ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ :=
          m2.lintegral_prod_right'
        have b3 : Measurable fun h => ∫⁻ x, I x * (S x).indicator (1 : X → ℝ≥0∞) h ∂μ :=
          m3.lintegral_prod_right'
        rw [lintegral_add_right _ (b3.const_mul _),
          lintegral_add_right _ (b2.const_mul _), lintegral_const_mul _ b1, lintegral_const_mul _ b2,
          lintegral_const_mul _ b3]
    _ ≤ 2 ^ p * (∫⁻ h in ball 0 L, modN μ p G h ∂μ) +
          (2 * ENNReal.ofReal Λ) ^ p *
            (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 L, modN μ p G (s • h) ∂μ) +
          2 ^ p * ((μ (ball 0 (2 * L)) / M) * massU μ p ψ G (2 * Λ * u)) := by
        refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_right ?_ _)
        · refine (mul_le_mul_right (rem_le μ hp hG hR L) _).trans ?_
          rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.ofReal_mul (by positivity)]
          have : 2 / u * L = 2 * Λ := by rw [hL]; field_simp
          rw [this, ENNReal.ofReal_mul (by norm_num)]
          simp
        · rw [lintegral_lintegral_swap m3.aemeasurable]
          calc _ ≤ ∫⁻ x, I x * μ (S x) ∂μ := by
                refine lintegral_mono fun x => ?_
                rw [lintegral_const_mul _ (measurable_one.indicator (hSx x)),
                  lintegral_indicator_one (hSx x)]
                exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
            _ ≤ ∫⁻ x, I x * (μ (ball 0 (2 * L)) / M) ∂μ := lintegral_mono hslab
            _ = _ := by
                rw [lintegral_mul_const _ (hgm _), mul_comm]; rfl
    _ ≤ _ := by
        rw [osc, add_mul, mul_add, mul_add]
        rw [mul_assoc (2 ^ p) (_ / _)]
        gcongr ?_ + _
        exact add_le_add le_self_add le_add_self
