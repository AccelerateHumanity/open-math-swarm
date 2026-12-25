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

/-- `2 ^ (-k)`. -/
noncomputable def rr (k : ℕ) : ℝ := (1 / 2) ^ k

lemma rr_pos (k : ℕ) : 0 < rr k := by unfold rr; positivity

lemma ofReal_rr (k : ℕ) : ENNReal.ofReal (rr k) = (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [rr, ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma ofReal_rr_rpow (b : ℝ) (k : ℕ) :
    ENNReal.ofReal (rr k) ^ (-b) = ((2 : ℝ≥0∞) ^ b) ^ k := by
  rw [ofReal_rr, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_pow, inv_inv,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm]

lemma two_rpow_ne_top (b : ℝ) : (2 : ℝ≥0∞) ^ b ≠ ∞ :=
  ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)

lemma two_rpow_ne_zero (b : ℝ) : (2 : ℝ≥0∞) ^ b ≠ 0 := by
  exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'

lemma ball_rr (k : ℕ) :
    μ (ball (0 : X) (rr k)) = (2⁻¹ ^ Module.finrank ℝ X) ^ k * μ (ball 0 1) := by
  rw [Measure.addHaar_ball_of_pos μ _ (rr_pos k), ENNReal.ofReal_pow (rr_pos k).le, ofReal_rr]
  congr 1
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Existence of the number of scales to jump. -/
lemma exists_scale (C a : ℝ) (hC : 0 < C) (ha : a < 1) :
    ∃ q M : ℕ, 3 ≤ q ∧ M ≠ 0 ∧ (15 * M : ℝ) ≤ 2 ^ (q - 1) ∧ C * (2 ^ a) ^ q ≤ M := by
  have h1 : Tendsto (fun q : ℕ => ((2 : ℝ) ^ (a - 1)) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h2 : Tendsto (fun q : ℕ => ((1 : ℝ) / 2) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 : Tendsto (fun q : ℕ => 15 * (C * ((2 : ℝ) ^ (a - 1)) ^ q + 2 * (1 / 2) ^ q)) atTop
      (𝓝 0) := by
    simpa using ((h1.const_mul C).add (h2.const_mul 2)).const_mul 15
  obtain ⟨q, hq, hq3⟩ := ((h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_ge_atTop 3)).exists
  refine ⟨q, ⌈C * (2 ^ a) ^ q⌉₊ + 1, hq3, by omega, ?_, ?_⟩
  · have h4 : (⌈C * (2 ^ a) ^ q⌉₊ : ℝ) < C * (2 ^ a) ^ q + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : ((2 : ℝ) ^ (a - 1)) ^ q * 2 ^ q = (2 ^ a) ^ q := by
      rw [← mul_pow, Real.rpow_sub_one (by norm_num)]
      congr 1; field_simp
    have h6 : ((1 : ℝ) / 2) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
    have h7 : (2 : ℝ) ^ (q - 1) = 1 / 2 * 2 ^ q := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    have h8 : (0 : ℝ) < 2 ^ q := by positivity
    push_cast
    rw [h7]
    calc 15 * ((⌈C * (2 ^ a) ^ q⌉₊ : ℝ) + 1) ≤ 15 * (C * (2 ^ a) ^ q + 2) := by linarith
      _ = 15 * (C * ((2 : ℝ) ^ (a - 1)) ^ q + 2 * (1 / 2) ^ q) * 2 ^ q := by
        rw [← h5]; linear_combination (-30 : ℝ) * h6
      _ ≤ _ := by gcongr
  · push_cast
    linarith [Nat.le_ceil (C * ((2 : ℝ) ^ a) ^ q)]

/-- The recursion, weighted form. -/
lemma recursion_weighted (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a < 1) :
    ∃ q : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G → ∀ k : ℕ,
      ((2 : ℝ≥0∞) ^ a) ^ (k + q) * massU μ p ψ G (rr (k + q)) ≤
        C * (((2 : ℝ≥0∞) ^ (Module.finrank ℝ X + a)) ^ (k + 1) * osc μ p G (rr (k + 1))) +
        2⁻¹ * (((2 : ℝ≥0∞) ^ a) ^ k * massU μ p ψ G (rr k)) := by
  set n := Module.finrank ℝ X with hn
  obtain ⟨q, M, hq, hM0, hM1, hM2⟩ := exists_scale (2 * (2 ^ p * 2 ^ n)) a (by positivity) ha
  set A : ℝ≥0∞ := 2 ^ a with hA
  set β := μ (ball (0 : X) 1) with hβ
  have hβ0 : β ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  have hAt : A ≠ ∞ := two_rpow_ne_top a
  have hA0 : A ≠ 0 := two_rpow_ne_zero a
  set Λ : ℝ := 2 ^ (q - 1) with hΛ
  set C0 : ℝ≥0∞ := 2 ^ p + (2 * ENNReal.ofReal Λ) ^ p with hC0
  have hC0t : C0 ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨two_rpow_ne_top p, ENNReal.rpow_ne_top_of_nonneg (by linarith) ?_⟩
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨q, β⁻¹ * A ^ (q - 1) * C0, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hβ0)
      (ENNReal.pow_ne_top hAt)) hC0t
  intro ψ G hψ hG hR k
  have hΛ3 : (3 : ℝ) ≤ Λ := by
    have : (2 : ℝ) ^ 2 ≤ Λ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h := recursion μ hp hψ hG hR (rr (k + q)) Λ (rr_pos _) hΛ3 M hM0 hM1
  have e1 : Λ * rr (k + q) = rr (k + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [hΛ, rr, Nat.add_sub_cancel]
    rw [show k + (r + 1) = r + (k + 1) by ring, pow_add _ r, ← mul_assoc, ← mul_pow]
    norm_num
  have e2 : 2 * (Λ * rr (k + q)) = rr k := by
    rw [e1]; simp only [rr, pow_succ]; ring
  rw [e2, mul_assoc 2 Λ, e2, e1, ball_rr, ball_rr, ← hβ, ← hn] at h
  set d2 : ℝ≥0∞ := 2⁻¹ ^ n with hd2
  have hd : (2 : ℝ≥0∞) ^ n * d2 = 1 := by
    rw [hd2, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hB : (2 : ℝ≥0∞) ^ ((n : ℝ) + a) = 2 ^ n * A := by
    rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_natCast]
  set U1 := massU μ p ψ G (rr (k + q))
  set U0 := massU μ p ψ G (rr k)
  set o := osc μ p G (rr (k + 1))
  have hq1 : k + q = (k + 1) + (q - 1) := by omega
  -- multiply
  have h2 : (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) * (d2 ^ (k + 1) * β * U1) =
      A ^ (k + q) * U1 := by
    calc _ = (β⁻¹ * β) * (A ^ (q - 1) * A ^ (k + 1)) * (2 ^ n * d2) ^ (k + 1) * U1 := by ring
      _ = _ := by
        rw [hd, ENNReal.inv_mul_cancel hβ0 hβt, ← pow_add, hq1, add_comm (q - 1)]; simp
  have h3 : (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) * (2 ^ p * (d2 ^ k * β / M) * U0) =
      (2 ^ p * 2 ^ n * A ^ q / M) * (A ^ k * U0) := by
    have : A ^ q = A ^ (q - 1) * A := by rw [← pow_succ]; congr 1; omega
    rw [this]
    simp only [div_eq_mul_inv]
    calc _ = (β⁻¹ * β) * (2 ^ n * d2) ^ k *
          ((2 ^ p * 2 ^ n * (A ^ (q - 1) * A) * (M : ℝ≥0∞)⁻¹) * (A ^ k * U0)) := by ring
      _ = _ := by rw [hd, ENNReal.inv_mul_cancel hβ0 hβt]; simp
  have h4 : 2 ^ p * 2 ^ n * A ^ q / M ≤ 2⁻¹ := by
    have h5 : ENNReal.ofReal (2 * (2 ^ p * 2 ^ n) * (2 ^ a) ^ q) ≤ M := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hM2
    have h6 : ENNReal.ofReal (2 * (2 ^ p * 2 ^ n) * (2 ^ a) ^ q) =
        2 * (2 ^ p * 2 ^ n * A ^ q) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
      simp [hA, mul_assoc]
    rw [h6] at h5
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact h5
  calc A ^ (k + q) * U1 = _ := h2.symm
    _ ≤ (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) *
        (C0 * o + 2 ^ p * (d2 ^ k * β / M) * U0) := by gcongr
    _ = β⁻¹ * A ^ (q - 1) * C0 * ((2 ^ n * A) ^ (k + 1) * o) +
        (2 ^ p * 2 ^ n * A ^ q / M) * (A ^ k * U0) := by rw [mul_add, h3]; ring
    _ ≤ _ := by rw [hB]; gcongr

lemma rr_anti {i j : ℕ} (h : i ≤ j) : rr j ≤ rr i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The geometric constant. -/
noncomputable def geo (B : ℝ≥0∞) : ℝ≥0∞ := (1 - B⁻¹)⁻¹

lemma geo_ne_top {B : ℝ≥0∞} (hB : 1 < B) : geo B ≠ ∞ := by
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  exact ENNReal.inv_lt_one.2 hB

lemma geo_eq {B : ℝ≥0∞} (hB : 1 < B) (hBt : B ≠ ∞) : geo B * B⁻¹ + 1 = geo B := by
  have h0 : B⁻¹ < 1 := ENNReal.inv_lt_one.2 hB
  have h := ENNReal.tsum_geometric B⁻¹
  have h2 := tsum_eq_zero_add' (f := fun n : ℕ => B⁻¹ ^ n) ENNReal.summable
  simp only [pow_succ, ENNReal.tsum_mul_right, pow_zero] at h2
  rw [geo, ← h, add_comm]
  exact h2.symm

lemma one_lt_two_rpow {b : ℝ} (hb : 0 < b) : (1 : ℝ≥0∞) < 2 ^ b :=
  ENNReal.one_lt_rpow (by norm_num) hb

lemma rpow_neg_anti {b : ℝ} (hb : 0 ≤ b) {x y : ℝ≥0∞} (h : x ≤ y) : y ^ (-b) ≤ x ^ (-b) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow h hb

lemma pow_le_of_mem_ball {b : ℝ} (hb : 0 < b) {k : ℕ} {h : X} (hh : h ∈ ball (0 : X) (rr k)) :
    ((2 : ℝ≥0∞) ^ b) ^ k ≤ ‖h‖ₑ ^ (-b) := by
  rw [← ofReal_rr_rpow]
  refine rpow_neg_anti hb.le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hh).le

lemma pw_sum {b : ℝ} (hb : 0 < b) (K : ℕ) (h : X) :
    ∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h ≤
      geo (2 ^ b) * (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h := by
  set B : ℝ≥0∞ := 2 ^ b with hB
  have hB1 : 1 < B := one_lt_two_rpow hb
  have hBt : B ≠ ∞ := two_rpow_ne_top b
  have hB0 : B ≠ 0 := two_rpow_ne_zero b
  have hg := geo_eq hB1 hBt
  set t : ℕ → ℝ≥0∞ := fun j =>
    (ball (0 : X) (rr (K + j))).indicator (fun _ => B ^ (K + j)) h with ht
  have h1 : ∀ N, h ∈ ball (0 : X) (rr (K + N)) →
      ∑ j ∈ Finset.range (N + 1), t j ≤ geo B * B ^ (K + N) := by
    intro N
    induction N with
    | zero =>
      intro hh
      simp only [zero_add, Finset.sum_range_one, ht, Set.indicator_of_mem hh]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← hg]; exact le_add_self
    | succ N ih =>
      intro hh
      rw [Finset.sum_range_succ]
      have h2 : t (N + 1) = B ^ (K + (N + 1)) := Set.indicator_of_mem hh _
      have h3 := ih (ball_subset_ball (rr_anti (by omega)) hh)
      rw [h2]
      calc _ ≤ geo B * B ^ (K + N) + B ^ (K + (N + 1)) := by gcongr
        _ = (geo B * B⁻¹ + 1) * B ^ (K + (N + 1)) := by
          have : B⁻¹ * B ^ (K + (N + 1)) = B ^ (K + N) := by
            rw [← add_assoc, pow_succ', ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
          rw [add_mul, mul_assoc, this, one_mul]
        _ = _ := by rw [hg]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hh : h ∈ ball (0 : X) (rr (K + N))
    · refine (h1 N hh).trans ?_
      rw [Set.indicator_of_mem (ball_subset_ball (rr_anti (by omega)) hh)]
      gcongr
      exact pow_le_of_mem_ball hb hh
    · rw [Finset.sum_range_succ]
      have : t N = 0 := Set.indicator_of_notMem hh _
      change _ + t N ≤ _
      rw [this, add_zero]; exact ih

lemma exists_rr_le {x : ℝ} (hx : 0 < x) : ∃ k, rr k ≤ x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨k, hk.le⟩

lemma pw_le {b : ℝ} (hb : 0 < b) (K : ℕ) (h : X) (hh0 : h ≠ 0) :
    (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h ≤
    2 ^ b * ∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
      (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h := by
  classical
  by_cases hh : h ∈ ball (0 : X) (rr K)
  swap
  · rw [Set.indicator_of_notMem hh]; exact zero_le
  rw [Set.indicator_of_mem hh]
  have hex : ∃ j, h ∉ ball (0 : X) (rr (K + j)) := by
    obtain ⟨k, hk⟩ := exists_rr_le (norm_pos_iff.2 hh0)
    refine ⟨k, fun hc => ?_⟩
    have := mem_ball_zero_iff.1 hc
    linarith [rr_anti (show k ≤ K + k by omega)]
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h0 => by rw [h0] at hm; exact hm hh
  obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hm2 : h ∈ ball (0 : X) (rr (K + m)) := by
    by_contra hc
    have := Nat.find_min' hex hc
    omega
  rw [hm1, mem_ball_zero_iff, not_lt] at hm
  calc ‖h‖ₑ ^ (-b) ≤ ((2 : ℝ≥0∞) ^ b) ^ (K + (m + 1)) := by
        rw [← ofReal_rr_rpow]
        refine rpow_neg_anti hb.le ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hm
    _ = 2 ^ b * (ball (0 : X) (rr (K + m))).indicator
      (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + m)) h := by
        rw [Set.indicator_of_mem hm2, ← add_assoc, pow_succ']
    _ ≤ _ := by
        gcongr
        exact ENNReal.le_tsum (f := fun j => (ball (0 : X) (rr (K + j))).indicator
          (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) m

lemma sum_ball {b : ℝ} (hb : 0 < b) (K : ℕ) {Φ : X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * ∫⁻ h in ball 0 (rr (K + j)), Φ h ∂μ ≤
      geo (2 ^ b) * ∫⁻ h in ball 0 (rr K), ‖h‖ₑ ^ (-b) * Φ h ∂μ := by
  calc _ = ∫⁻ h, (∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
        (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) * Φ h ∂μ := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum]
        · congr 1; ext j
          rw [← lintegral_const_mul _ hΦ, ← lintegral_indicator measurableSet_ball]
          congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr (K + j)) <;> simp [hh]
        · intro j
          exact ((measurable_const.indicator measurableSet_ball).mul hΦ).aemeasurable
    _ ≤ ∫⁻ h, (geo (2 ^ b) * (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h) * Φ h ∂μ :=
        lintegral_mono fun h => mul_le_mul_left (pw_sum hb K h) _
    _ = _ := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul]
        · congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr K) <;> simp [hh, mul_assoc]
        · exact Measurable.indicator (by fun_prop) measurableSet_ball

lemma ball_le_sum [Nontrivial X] {b : ℝ} (hb : 0 < b) (K : ℕ) {Φ : X → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ h in ball 0 (rr K), ‖h‖ₑ ^ (-b) * Φ h ∂μ ≤
    2 ^ b * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * ∫⁻ h in ball 0 (rr (K + j)), Φ h ∂μ := by
  calc _ = ∫⁻ h, (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h * Φ h ∂μ := by
        rw [← lintegral_indicator measurableSet_ball]
        congr 1; ext h
        by_cases hh : h ∈ ball (0 : X) (rr K) <;> simp [hh]
    _ ≤ ∫⁻ h, 2 ^ b * ((∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
        (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) * Φ h) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne μ (0 : X)] with h hh
        rw [← mul_assoc]
        exact mul_le_mul_left (pw_le hb K h hh) _
    _ = _ := by
        rw [lintegral_const_mul]
        swap
        · refine Measurable.mul ?_ hΦ
          exact Measurable.tsum fun j => measurable_const.indicator measurableSet_ball
        congr 1
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum]
        · congr 1; ext j
          rw [← lintegral_const_mul _ hΦ, ← lintegral_indicator measurableSet_ball]
          congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr (K + j)) <;> simp [hh]
        · intro j
          exact ((measurable_const.indicator measurableSet_ball).mul hΦ).aemeasurable

/-- Weighted energy on small increments. -/
noncomputable def energy {V : Type*} [NormedAddCommGroup V] (p b r : ℝ) (f : X → V) : ℝ≥0∞ :=
  ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * modN μ p f h ∂μ

lemma scaled_le {b r s : ℝ} (hb : (Module.finrank ℝ X : ℝ) ≤ b) (hs : 0 < s) (hs1 : s ≤ 1)
    {Φ : X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * Φ (s • h) ∂μ ≤ ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * Φ h ∂μ := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  set Ψ : X → ℝ≥0∞ := (ball (0 : X) r).indicator fun h => ‖h‖ₑ ^ (-b) * Φ h with hΨ
  have hΨm : Measurable Ψ := Measurable.indicator (by fun_prop) measurableSet_ball
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have h1 : ∫⁻ h, Ψ (s • h) ∂μ =
      ENNReal.ofReal |(s ^ Module.finrank ℝ X)⁻¹| * ∫⁻ h, Ψ h ∂μ := by
    rw [← lintegral_map hΨm (measurable_const_smul s), Measure.map_addHaar_smul μ hs.ne',
      lintegral_smul_measure]
    rfl
  calc _ = ∫⁻ h, (ball (0 : X) r).indicator (fun h => ‖h‖ₑ ^ (-b) * Φ (s • h)) h ∂μ :=
        (lintegral_indicator measurableSet_ball _).symm
    _ ≤ ∫⁻ h, ENNReal.ofReal s ^ b * Ψ (s • h) ∂μ := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ ball (0 : X) r
        · have hsh : s • h ∈ ball (0 : X) r := by
            rw [mem_ball_zero_iff] at hh ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
            exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt hh
          rw [Set.indicator_of_mem hh, hΨ, Set.indicator_of_mem hsh, ← mul_assoc]
          refine le_of_eq ?_
          congr 1
          rw [enorm_smul, Real.enorm_eq_ofReal hs.le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top enorm_ne_top, ← mul_assoc,
            ← ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top]
          simp
        · rw [Set.indicator_of_notMem hh]; exact zero_le
    _ = (ENNReal.ofReal s ^ b * ENNReal.ofReal |(s ^ Module.finrank ℝ X)⁻¹|) * ∫⁻ h, Ψ h ∂μ := by
        rw [lintegral_const_mul _ (by fun_prop), h1, mul_assoc]
    _ ≤ 1 * ∫⁻ h, Ψ h ∂μ := by
        gcongr
        rw [abs_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hs,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
        rw [← div_eq_mul_inv, div_le_one (by positivity), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hs hs1 hb
    _ = _ := by rw [one_mul, hΨ, lintegral_indicator measurableSet_ball]

lemma modN_zero {V : Type*} [NormedAddCommGroup V] {p : ℝ} (hp : 1 ≤ p) (f : X → V) :
    modN μ p f 0 = 0 := by
  simp [modN, show 0 < p by linarith]

lemma osc_sum {p b : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b) (hb : (Module.finrank ℝ X : ℝ) ≤ b)
    {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (K : ℕ) :
    ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * osc μ p G (rr (K + j)) ≤
      2 * geo (2 ^ b) * energy μ p b (rr K) G := by
  have hN := measurable_modN (p := p) μ hG
  have h2 : Measurable fun z : X × ℝ => modN μ p G (z.2 • z.1) := hN.comp (by fun_prop)
  simp_rw [osc, mul_add]
  rw [ENNReal.tsum_add]
  have h1 := sum_ball μ hb0 K hN
  have hm : ∀ r, Measurable fun s : ℝ => ∫⁻ h in ball 0 r, modN μ p G (s • h) ∂μ := fun r =>
    Measurable.lintegral_prod_right' (f := fun z : ℝ × X => modN μ p G (z.1 • z.2))
      (hN.comp (by fun_prop))
  have h3 : ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) *
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 (rr (K + j)), modN μ p G (s • h) ∂μ ≤
      geo (2 ^ b) * energy μ p b (rr K) G := by
    calc _ = ∫⁻ s in Icc (0 : ℝ) 1, ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) *
          ∫⁻ h in ball 0 (rr (K + j)), modN μ p G (s • h) ∂μ := by
          rw [lintegral_tsum fun j => ((hm _).const_mul _).aemeasurable]
          congr 1; ext j
          rw [lintegral_const_mul _ (hm _)]
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, geo (2 ^ b) * energy μ p b (rr K) G := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          refine (sum_ball μ hb0 K (Φ := fun h => modN μ p G (s • h))
            (hN.comp (by fun_prop))).trans ?_
          gcongr
          rcases hs.1.eq_or_lt with h0 | h0
          · simp [← h0, modN_zero μ hp]
          · exact scaled_le μ hb h0 hs.2 hN
      _ = _ := by simp
  calc _ ≤ geo (2 ^ b) * energy μ p b (rr K) G + geo (2 ^ b) * energy μ p b (rr K) G :=
        add_le_add h1 h3
    _ = _ := by ring

/-- Weighted sum of sublevel masses. -/
noncomputable def TT (p a : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (K : ℕ) : ℝ≥0∞ :=
  ∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (K + j) * massU μ p ψ G (rr (K + j))

lemma massU_le (p : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (u : ℝ) :
    massU μ p ψ G u ≤ ∫⁻ x, ‖G x‖ₑ ^ p ∂μ :=
  lintegral_mono fun _ => Set.indicator_le_self _ _ _

lemma energy_mono {V : Type*} [NormedAddCommGroup V] (p b : ℝ) (f : X → V) {i j : ℕ}
    (h : i ≤ j) : energy μ p b (rr j) f ≤ energy μ p b (rr i) f :=
  lintegral_mono_set (ball_subset_ball (rr_anti h))

lemma half_absorb {S P : ℝ≥0∞} (hS : S ≠ ∞) (h : S ≤ P + 2⁻¹ * S) : S ≤ 2 * P := by
  have h1 : S = 2⁻¹ * S + 2⁻¹ * S := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : 2⁻¹ * S ≠ ∞ := ENNReal.mul_ne_top (by simp) hS
  have h3 : 2⁻¹ * S ≤ P := by
    have : 2⁻¹ * S + 2⁻¹ * S ≤ P + 2⁻¹ * S := by rw [← h1]; exact h
    exact (ENNReal.add_le_add_iff_right h2).1 this
  calc S = 2⁻¹ * S + 2⁻¹ * S := h1
    _ ≤ P + P := add_le_add h3 h3
    _ = 2 * P := by ring

lemma T_bounds (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1) :
    ∃ q : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G →
      (∀ K, TT μ p a ψ G (K + q) ≤
        C * energy μ p (Module.finrank ℝ X + a) (rr K) G + 2⁻¹ * TT μ p a ψ G K) ∧
      (∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≠ ∞ → TT μ p a ψ G 0 ≤
        C * (∫⁻ x, ‖G x‖ₑ ^ p ∂μ + energy μ p (Module.finrank ℝ X + a) (rr 0) G)) := by
  obtain ⟨q, C, hC, hrec⟩ := recursion_weighted (X := X) μ p a hp ha0.le ha
  set b : ℝ := Module.finrank ℝ X + a with hbdef
  have hb0 : 0 < b := by positivity
  have hb : (Module.finrank ℝ X : ℝ) ≤ b := by linarith
  set A : ℝ≥0∞ := 2 ^ a with hA
  have hAt : A ≠ ∞ := two_rpow_ne_top a
  set C1 : ℝ≥0∞ := C * (2 * geo (2 ^ b)) with hC1
  have hC1t : C1 ≠ ∞ := ENNReal.mul_ne_top hC
    (ENNReal.mul_ne_top (by simp) (geo_ne_top (one_lt_two_rpow hb0)))
  set C2 : ℝ≥0∞ := ∑ k ∈ Finset.range q, A ^ k with hC2
  have hC2t : C2 ≠ ∞ := (ENNReal.sum_lt_top.2 fun k _ => (ENNReal.pow_ne_top hAt).lt_top).ne
  refine ⟨q, 2 * (C1 + C2), ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hC1t, hC2t⟩), ?_⟩
  intro ψ G hψ hG hR
  have hrec := hrec ψ G hψ hG hR
  have hosc : ∀ K, ∑' j : ℕ, C * (((2 : ℝ≥0∞) ^ b) ^ (K + j + 1) * osc μ p G (rr (K + j + 1))) ≤
      C1 * energy μ p b (rr K) G := by
    intro K
    rw [ENNReal.tsum_mul_left, hC1, mul_assoc]
    gcongr
    have h := osc_sum μ hp hb0 hb hG (K + 1)
    simp only [show ∀ j, K + 1 + j = K + j + 1 from fun j => by ring] at h
    refine h.trans ?_
    gcongr
    exact energy_mono μ p b G (by omega)
  constructor
  · intro K
    calc TT μ p a ψ G (K + q) = ∑' j : ℕ, A ^ (K + j + q) * massU μ p ψ G (rr (K + j + q)) := by
          unfold TT
          congr 1; ext j
          rw [show K + q + j = K + j + q by ring]
      _ ≤ ∑' j : ℕ, (C * (((2 : ℝ≥0∞) ^ b) ^ (K + j + 1) * osc μ p G (rr (K + j + 1))) +
          2⁻¹ * (A ^ (K + j) * massU μ p ψ G (rr (K + j)))) :=
          ENNReal.tsum_le_tsum fun j => hrec (K + j)
      _ ≤ C1 * energy μ p b (rr K) G + 2⁻¹ * TT μ p a ψ G K := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left (a := 2⁻¹)]
          exact add_le_add (hosc K) le_rfl
      _ ≤ _ := by
          gcongr
          calc C1 ≤ C1 + C2 := le_self_add
            _ ≤ 2 * (C1 + C2) := le_mul_of_one_le_left zero_le (by norm_num)
  · intro hGp
    set Gp := ∫⁻ x, ‖G x‖ₑ ^ p ∂μ with hGpdef
    set E := energy μ p b (rr 0) G
    refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    simp only [zero_add]
    set t : ℕ → ℝ≥0∞ := fun k => A ^ k * massU μ p ψ G (rr k) with ht
    have htt : ∀ k, t k ≤ A ^ k * Gp := fun k => mul_le_mul_right (massU_le μ p ψ G _) _
    have hS : ∑ k ∈ Finset.range m, t k ≠ ∞ :=
      (ENNReal.sum_lt_top.2 fun k _ => ((htt k).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_ne_top hAt).lt_top hGp.lt_top))).ne
    have h1 : ∑ k ∈ Finset.range m, t k ≤ (C2 * Gp + C1 * E) + 2⁻¹ * ∑ k ∈ Finset.range m, t k := by
      calc ∑ k ∈ Finset.range m, t k ≤ ∑ k ∈ Finset.range (q + m), t k :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = ∑ k ∈ Finset.range q, t k + ∑ k ∈ Finset.range m, t (q + k) :=
            Finset.sum_range_add _ _ _
        _ ≤ C2 * Gp + ∑ k ∈ Finset.range m,
            (C * (((2 : ℝ≥0∞) ^ b) ^ (0 + k + 1) * osc μ p G (rr (0 + k + 1))) + 2⁻¹ * t k) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
            · rw [hC2, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => htt k
            · rw [zero_add, add_comm q k]; exact hrec k
        _ ≤ C2 * Gp + (C1 * E + 2⁻¹ * ∑ k ∈ Finset.range m, t k) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            gcongr
            exact (ENNReal.sum_le_tsum _).trans (hosc 0)
        _ = _ := by ring
    refine (half_absorb hS h1).trans ?_
    calc 2 * (C2 * Gp + C1 * E) ≤ 2 * ((C1 + C2) * Gp + (C1 + C2) * E) := by
          gcongr
          · exact le_add_self
          · exact le_self_add
      _ = _ := by ring

/-- The gradient vanishes a.e. on the zero set. -/
lemma vanish {p : ℝ} (hp : 1 ≤ p) {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ)
    (hG : Measurable G) (hR : Rem μ ψ G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≠ ∞)
    (hN : Tendsto (modN μ p G) (𝓝 0) (𝓝 0)) : ∀ᵐ x ∂μ, ψ x = 0 → G x = 0 := by
  obtain ⟨q, C, hC, hrec⟩ := recursion_weighted (X := X) μ p 0 hp le_rfl one_pos
  have hrec := hrec ψ G hψ hG hR
  set n := Module.finrank ℝ X with hn
  set β := μ (ball (0 : X) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  simp only [ENNReal.rpow_zero, one_pow, one_mul, add_zero, ENNReal.rpow_natCast] at hrec
  -- oscillation tends to zero
  have hosc : Tendsto (fun k : ℕ => C * (((2 : ℝ≥0∞) ^ n) ^ (k + 1) * osc μ p G (rr (k + 1))))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ C * (2 * β * η) ≤ ε := by
      have hc : C * (2 * β) ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (by simp) hβt)
      refine ⟨ε / (C * (2 * β) + 1), ENNReal.div_pos hε.ne' (by simp [hc]), ?_⟩
      calc C * (2 * β * (ε / (C * (2 * β) + 1))) = (C * (2 * β)) * (ε / (C * (2 * β) + 1)) := by
            ring
        _ ≤ (C * (2 * β) + 1) * (ε / (C * (2 * β) + 1)) := by gcongr; exact le_self_add
        _ ≤ ε := ENNReal.mul_div_le
    obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1
      ((ENNReal.tendsto_nhds_zero.1 hN) η hη0)
    obtain ⟨k0, hk0⟩ := exists_rr_le hδ
    refine ⟨k0, fun k hk => le_trans (mul_le_mul_right ?_ _) hη⟩
    have hr : rr (k + 1) ≤ δ := (rr_anti (by omega)).trans hk0
    have h1 : ∫⁻ h in ball 0 (rr (k + 1)), modN μ p G h ∂μ ≤ η * μ (ball (0 : X) (rr (k + 1))) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_ball fun h hh => hδN h (ball_subset_ball hr hh)
    have h2 : ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 (rr (k + 1)), modN μ p G (s • h) ∂μ ≤
        η * μ (ball (0 : X) (rr (k + 1))) := by
      calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, η * μ (ball (0 : X) (rr (k + 1))) := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            rw [← setLIntegral_const]
            refine setLIntegral_mono' measurableSet_ball fun h hh => hδN _ ?_
            rw [mem_ball_zero_iff] at hh ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh).trans_le hr
        _ = _ := by simp
    have hd : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    calc ((2 : ℝ≥0∞) ^ n) ^ (k + 1) * osc μ p G (rr (k + 1)) ≤ ((2 : ℝ≥0∞) ^ n) ^ (k + 1) *
          (η * μ (ball (0 : X) (rr (k + 1))) + η * μ (ball (0 : X) (rr (k + 1)))) := by
          gcongr; exact add_le_add h1 h2
      _ = (2 ^ n * 2⁻¹ ^ n) ^ (k + 1) * (2 * β * η) := by rw [ball_rr]; ring
      _ = _ := by rw [hd]; simp
  set Z := ∫⁻ x, {x | ψ x = 0}.indicator (fun x => ‖G x‖ₑ ^ p) x ∂μ with hZ
  have hZm : MeasurableSet {x | ψ x = 0} := hψ (measurableSet_singleton 0)
  have hZU : ∀ k, Z ≤ massU μ p ψ G (rr k) := fun k => by
    refine lintegral_mono fun x => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hy, norm_zero]
    exact mul_nonneg (rr_pos k).le (norm_nonneg _)
  set U : ℕ → ℝ≥0∞ := fun k => massU μ p ψ G (rr k) with hUdef
  have hUanti : Antitone U := fun i j hij => by
    refine lintegral_mono fun x => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    exact hy.trans (mul_le_mul_of_nonneg_right (rr_anti hij) (norm_nonneg _))
  have hUt := tendsto_atTop_iInf hUanti
  set V := ⨅ k, U k with hV
  have hVt : V ≠ ∞ := ((iInf_le U 0).trans_lt
    ((massU_le μ p ψ G _).trans_lt hGp.lt_top)).ne
  have hVle : V ≤ 0 + 2⁻¹ * V := by
    refine le_of_tendsto_of_tendsto (hUt.comp (tendsto_add_atTop_nat q))
      (hosc.add (ENNReal.Tendsto.const_mul hUt (Or.inr (by simp)))) ?_
    exact Eventually.of_forall fun k => hrec k
  have hV0 : V = 0 := by simpa using half_absorb hVt hVle
  have hZ0 : Z = 0 := le_antisymm ((le_iInf hZU).trans hV0.le) zero_le
  rw [hZ, lintegral_eq_zero_iff ((by fun_prop : Measurable fun x => ‖G x‖ₑ ^ p).indicator hZm)]
    at hZ0
  filter_upwards [hZ0] with x hx hx0
  rw [Set.indicator_of_mem (by exact hx0)] at hx
  have h3 : ‖G x‖ₑ ^ p = 0 := hx
  rw [ENNReal.rpow_eq_zero_iff_of_pos (by linarith)] at h3
  rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at h3
  exact norm_le_zero_iff.1 h3

lemma tail_geo {D : ℝ≥0∞} (N K : ℕ) :
    ∑' j : ℕ, (if N ≤ K + j then D ^ (K + j) else 0) ≤ D ^ N * (1 - D)⁻¹ := by
  calc _ ≤ ∑' k : ℕ, (if N ≤ k then D ^ k else 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective K)
          (fun k : ℕ => if N ≤ k then D ^ k else 0)
    _ = ∑ k ∈ Finset.range N, (if N ≤ k then D ^ k else 0) +
        ∑' i : ℕ, (if N ≤ i + N then D ^ (i + N) else 0) :=
        (ENNReal.summable.sum_add_tsum_nat_add' (f := fun k : ℕ => if N ≤ k then D ^ k else 0)).symm
    _ = _ := by
        rw [Finset.sum_eq_zero, zero_add]
        · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add, ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_geometric, mul_comm]
        · intro k hk
          rw [if_neg (by simpa using hk)]

/-- One-dimensional summation over scales. -/
lemma scales {p a : ℝ} (hp : 1 ≤ p) (ha : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ρ : ℝ≥0∞) (K κ : ℕ), K ≤ κ →
      ∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p ≤
        C * (∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) +
          ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ) := by
  have hp0 : 0 ≤ p := by linarith
  set A : ℝ≥0∞ := 2 ^ a with hA
  set D : ℝ≥0∞ := 2 ^ (a - p) with hD
  set Q : ℝ≥0∞ := 2 ^ p with hQ
  have hD1 : D < 1 := by
    rw [hD, show a - p = -(p - a) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by linarith))
  have hDQ : D * Q = A := by
    rw [hD, hQ, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]; congr 1; ring
  have hhalf : (2⁻¹ : ℝ≥0∞) ^ p * Q = 1 := by
    rw [hQ, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.inv_mul_cancel (by simp) (by simp)]
    simp
  have hAD : A * 2⁻¹ ^ p = D := by
    rw [← hDQ, mul_assoc, mul_comm Q, hhalf, mul_one]
  have hg2 : (1 - D)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hD1).ne'
  have hpk : ∀ (x : ℝ≥0∞) (k : ℕ), (x ^ k) ^ p = (x ^ p) ^ k := fun x k => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]
  -- the term bound
  have hterm : ∀ (ρ : ℝ≥0∞) (k N : ℕ), ρ ≤ 2 ^ N →
      A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤ Q ^ N * D ^ k := by
    intro ρ k N hρ
    calc A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤ A ^ k * (2⁻¹ ^ k * 2 ^ N) ^ p := by
          gcongr; exact (min_le_right _ _).trans (by gcongr)
      _ = (A * 2⁻¹ ^ p) ^ k * Q ^ N := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, hpk, hpk]; ring
      _ = _ := by rw [hAD, mul_comm]
  have hone : ∀ (ρ : ℝ≥0∞) (k : ℕ), 1 ≤ 2⁻¹ ^ k * ρ ↔ 2 ^ k ≤ ρ := by
    intro ρ k
    rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp),
      one_mul]
  refine ⟨1 + (1 - D)⁻¹ * A + (1 - D)⁻¹, ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp, ?_⟩, hg2⟩
    exact ENNReal.mul_ne_top hg2 (two_rpow_ne_top a)
  intro ρ K κ hK
  set S := ∑' j : ℕ, A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) with hS
  by_cases h1 : ρ ≤ 2 ^ K
  · calc _ ≤ ∑' j : ℕ, Q ^ K * (D ^ κ * D ^ j) :=
          ENNReal.tsum_le_tsum fun j => by rw [← pow_add]; exact hterm ρ _ K h1
      _ = (1 - D)⁻¹ * (Q ^ K * D ^ κ) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring
      _ ≤ _ := by
          gcongr
          · exact le_add_self
          · exact le_add_self
  have hSS : ∑' j : ℕ, A ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p ≤
      ∑' j : ℕ, A ^ (K + j) * min 1 (2⁻¹ ^ (K + j) * ρ) ^ p := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hK
    simp only [add_assoc]
    exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i)
      (fun j : ℕ => A ^ (K + j) * min 1 (2⁻¹ ^ (K + j) * ρ) ^ p)
  have hind : ∀ k : ℕ, 2 ^ k ≤ ρ → A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤
      A ^ k * (if 1 ≤ 2⁻¹ ^ k * ρ then (1 : ℝ≥0∞) else 0) := by
    intro k hk
    rw [if_pos ((hone ρ k).2 hk)]
    gcongr
    exact ENNReal.rpow_le_one (min_le_left _ _) hp0
  refine hSS.trans ?_
  by_cases h2 : ∀ k, 2 ^ k ≤ ρ
  · calc _ ≤ S := ENNReal.tsum_le_tsum fun j => hind _ (h2 _)
      _ ≤ 1 * S := by rw [one_mul]
      _ ≤ _ := by
          gcongr
          · rw [add_assoc]; exact le_self_add
          · exact le_self_add
  push Not at h2
  classical
  have hm := Nat.find_spec h2
  push Not at h1
  have hmK : K < Nat.find h2 := by
    by_contra hc
    push Not at hc
    have : (2 : ℝ≥0∞) ^ Nat.find h2 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hc
    exact absurd (hm.trans_le this) (not_lt.2 h1.le)
  obtain ⟨m, hm1⟩ : ∃ m, Nat.find h2 = m + 1 := ⟨Nat.find h2 - 1, by omega⟩
  have hmρ : 2 ^ m ≤ ρ := by
    by_contra hc
    have := Nat.find_min' h2 (not_le.1 hc)
    omega
  rw [hm1] at hm
  have hAm : A ^ m ≤ S := by
    have h := ENNReal.le_tsum (f := fun j : ℕ =>
      A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0)) (m - K)
    simp only [show K + (m - K) = m by omega] at h
    rwa [if_pos ((hone ρ m).2 hmρ), mul_one] at h
  calc _ ≤ ∑' j : ℕ, (A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) +
        Q ^ (m + 1) * (if m + 1 ≤ K + j then D ^ (K + j) else 0)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hj : m + 1 ≤ K + j
        · rw [if_pos hj]
          exact (hterm ρ _ _ hm.le).trans le_add_self
        · refine (hind _ (le_trans ?_ hmρ)).trans le_self_add
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ S + Q ^ (m + 1) * (D ^ (m + 1) * (1 - D)⁻¹) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        gcongr
        exact tail_geo _ _
    _ = S + (1 - D)⁻¹ * A * A ^ m := by
        rw [← mul_assoc, ← mul_pow, mul_comm Q, hDQ, pow_succ]; ring
    _ ≤ S + (1 - D)⁻¹ * A * S := by gcongr
    _ = (1 + (1 - D)⁻¹ * A) * S := by ring
    _ ≤ _ := mul_le_mul' le_self_add le_self_add

lemma unit_diff (z w : ℂ) (hw : w ≠ 0) :
    ‖(starRingEnd ℂ) z / (‖z‖ : ℂ) - (starRingEnd ℂ) w / (‖w‖ : ℂ)‖ ≤ 2 * ‖z - w‖ / ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_cases hz : z = 0
  · simp [hz, hw'.ne']
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  have h2 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  have h3 : (starRingEnd ℂ) z / (‖z‖ : ℂ) - (starRingEnd ℂ) w / (‖w‖ : ℂ) =
      ((starRingEnd ℂ) z * ((‖w‖ - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (starRingEnd ℂ) (z - w)) /
        ((‖z‖ : ℂ) * ‖w‖) := by
    rw [map_sub]; push_cast; field_simp; ring
  rw [h3, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm,
    div_le_div_iff₀ (by positivity) hw']
  have h4 : ‖(starRingEnd ℂ) z * ((‖w‖ - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (starRingEnd ℂ) (z - w)‖ ≤
      ‖z‖ * ‖z - w‖ + ‖z‖ * ‖z - w‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, norm_norm]
  nlinarith

lemma unit_le (z : ℂ) : ‖(starRingEnd ℂ) z / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- The phase-corrected gradient, operator valued. -/
noncomputable def PG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : X → X →L[ℝ] ℂ :=
  fun x => ((starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ)) • G x

lemma measurable_PG {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G) :
    Measurable (PG ψ G) := by
  unfold PG
  have : Measurable fun x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ) := by
    refine Measurable.div ?_ ?_
    · exact Complex.continuous_conj.measurable.comp hψ
    · exact Complex.measurable_ofReal.comp hψ.norm
  exact this.smul hG

/-- Weight. -/
noncomputable def wt (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (u : ℝ) (x : X) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal u * (‖G x‖ₑ / ‖ψ x‖ₑ))

lemma PG_diff (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) {u : ℝ} (hu : 0 < u) (x h : X) (hh : ‖h‖ < u) :
    ‖PG ψ G (x + h) - PG ψ G x‖ₑ ≤ ‖G (x + h) - G x‖ₑ +
      (ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x)) := by
  set P : X → ℂ := fun x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ) with hP
  have h1 : ‖PG ψ G (x + h) - PG ψ G x‖ ≤ ‖G (x + h) - G x‖ + ‖P (x + h) - P x‖ * ‖G x‖ := by
    have : PG ψ G (x + h) - PG ψ G x = P (x + h) • (G (x + h) - G x) + (P (x + h) - P x) • G x := by
      simp only [PG, hP]; module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)
  have h2 : ‖P (x + h) - P x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [unit_le (ψ (x + h)), unit_le (ψ x)]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  -- reduce to a bound for the second term
  suffices h3 : ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) ≤
      ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x) by
    calc ‖PG ψ G (x + h) - PG ψ G x‖ₑ ≤
          ENNReal.ofReal (‖G (x + h) - G x‖ + ‖P (x + h) - P x‖ * ‖G x‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1
      _ = ‖G (x + h) - G x‖ₑ + ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ofReal_norm]
      _ ≤ _ := by gcongr
  have hbig : wt ψ G u x = 1 → ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) ≤
      ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x) := by
    intro hw
    rw [hw, mul_one]
    refine le_trans ?_ le_add_self
    rw [← ofReal_norm (G x), e2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  by_cases hG0 : ‖G x‖ = 0
  · rw [hG0]; simp
  have hGpos : 0 < ‖G x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0)
  have hGe : ‖G x‖ₑ ≠ 0 := by
    rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.2 hGpos).ne'
  by_cases hψ0 : ψ x = 0
  · apply hbig
    have : ‖G x‖ₑ / ‖ψ x‖ₑ = ∞ := by
      rw [hψ0, enorm_zero]; exact ENNReal.div_zero hGe
    rw [wt, this, ENNReal.mul_top (by simpa using hu)]
    simp
  have hψpos : 0 < ‖ψ x‖ := norm_pos_iff.2 hψ0
  have hwe : ENNReal.ofReal u * (‖G x‖ₑ / ‖ψ x‖ₑ) = ENNReal.ofReal (u * ‖G x‖ / ‖ψ x‖) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos hψpos,
      ← ENNReal.ofReal_mul hu.le, mul_div_assoc]
  by_cases hw : 1 ≤ u * ‖G x‖ / ‖ψ x‖
  · apply hbig
    rw [wt, hwe]
    exact min_eq_left (by rwa [ENNReal.one_le_ofReal])
  push Not at hw
  have hwt : wt ψ G u x = ENNReal.ofReal (u * ‖G x‖ / ‖ψ x‖) := by
    rw [wt, hwe]
    exact min_eq_right (by rw [ENNReal.ofReal_le_one]; exact hw.le)
  rw [hwt, ← ofReal_norm, ← ofReal_norm (G x), e2, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / u by positivity),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set r := ‖ψ (x + h) - ψ x - G x h‖ with hr
  have h4 : ‖ψ (x + h) - ψ x‖ ≤ r + ‖G x‖ * u := by
    calc ‖ψ (x + h) - ψ x‖ = ‖(ψ (x + h) - ψ x - G x h) + G x h‖ := by congr 1; ring
      _ ≤ r + ‖G x h‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact ((G x).le_opNorm h).trans (by gcongr)
  have h5 : ‖P (x + h) - P x‖ ≤ 2 * (r + ‖G x‖ * u) / ‖ψ x‖ :=
    (unit_diff _ _ hψ0).trans (by gcongr)
  have h6 : ‖G x‖ / ‖ψ x‖ ≤ 1 / u := by
    rw [div_le_div_iff₀ hψpos hu]
    rw [div_lt_one hψpos] at hw
    linarith
  calc ‖P (x + h) - P x‖ * ‖G x‖ ≤ 2 * (r + ‖G x‖ * u) / ‖ψ x‖ * ‖G x‖ := by gcongr
    _ = 2 * r * (‖G x‖ / ‖ψ x‖) + 2 * (‖G x‖ * (u * ‖G x‖ / ‖ψ x‖)) := by ring
    _ ≤ 2 * r * (1 / u) + 2 * (‖G x‖ * (u * ‖G x‖ / ‖ψ x‖)) := by gcongr
    _ = _ := by ring

lemma measurable_wt {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (u : ℝ) : Measurable (wt ψ G u) := by
  unfold wt; fun_prop

lemma near_one {p : ℝ} (hp : 1 ≤ p) {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ)
    (hG : Measurable G) (hR : Rem μ ψ G) {u : ℝ} (hu : 0 < u) :
    ∫⁻ h in ball 0 u, modN μ p (PG ψ G) h ∂μ ≤ (2 ^ p * 2 ^ p * 2 ^ p) *
      (osc μ p G u + μ (ball 0 u) * ∫⁻ x, (‖G x‖ₑ * wt ψ G u x) ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  have h2p : (1 : ℝ≥0∞) ≤ 2 ^ p := ENNReal.one_le_rpow (by norm_num) (by linarith)
  have hwm := measurable_wt hψ hG u
  have m1 : Measurable fun z : X × X => ‖G (z.2 + z.1) - G z.2‖ₑ ^ p := by fun_prop
  have m2 : Measurable fun z : X × X => ‖ψ (z.2 + z.1) - ψ z.2 - G z.2 z.1‖ₑ ^ p := by
    have : Measurable fun z : X × X => G z.2 z.1 :=
      ContinuousLinearMap.measurable_apply₂.comp ((hG.comp measurable_snd).prodMk measurable_fst)
    exact ((((hψ.comp (by fun_prop)).sub (hψ.comp measurable_snd)).sub this).enorm).pow_const _
  have b1 := measurable_modN (p := p) μ hG
  have b2 : Measurable fun h => ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ := m2.lintegral_prod_right'
  set c : ℝ≥0∞ := ENNReal.ofReal (2 / u) with hc
  set W := ∫⁻ x, (‖G x‖ₑ * wt ψ G u x) ^ p ∂μ with hW
  calc _ ≤ ∫⁻ h in ball 0 u, (2 ^ p * modN μ p G h +
        2 ^ p * 2 ^ p * c ^ p * ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ +
        2 ^ p * 2 ^ p * 2 ^ p * W) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
        have a1 : Measurable fun x => ‖G (x + h) - G x‖ₑ ^ p :=
          m1.comp (f := fun x => (h, x)) (by fun_prop)
        have a2 : Measurable fun x => ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p :=
          m2.comp (f := fun x => (h, x)) (by fun_prop)
        have a3 : Measurable fun x => (‖G x‖ₑ * wt ψ G u x) ^ p := by fun_prop
        calc modN μ p (PG ψ G) h ≤ ∫⁻ x, (2 ^ p * ‖G (x + h) - G x‖ₑ ^ p +
              2 ^ p * 2 ^ p * c ^ p * ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p +
              2 ^ p * 2 ^ p * 2 ^ p * (‖G x‖ₑ * wt ψ G u x) ^ p) ∂μ := by
              refine lintegral_mono fun x => ?_
              calc _ ≤ (‖G (x + h) - G x‖ₑ +
                  (c * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x))) ^ p := by
                    gcongr
                    exact PG_diff ψ G hu x h (mem_ball_zero_iff.1 hh)
                _ ≤ 2 ^ p * (‖G (x + h) - G x‖ₑ ^ p +
                  2 ^ p * ((c * ‖ψ (x + h) - ψ x - G x h‖ₑ) ^ p +
                    (2 * (‖G x‖ₑ * wt ψ G u x)) ^ p)) := by
                    refine (add_rpow_le hp _ _).trans ?_
                    gcongr
                    exact add_rpow_le hp _ _
                _ = _ := by
                    rw [ENNReal.mul_rpow_of_nonneg c _ hp0, ENNReal.mul_rpow_of_nonneg 2 _ hp0]
                    ring
          _ = _ := by
              rw [lintegral_add_right _ (a3.const_mul _), lintegral_add_right _ (a2.const_mul _),
                lintegral_const_mul _ a1, lintegral_const_mul _ a2, lintegral_const_mul _ a3]
              rfl
    _ = 2 ^ p * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * c ^ p *
          (∫⁻ h in ball 0 u, ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (b2.const_mul _),
          lintegral_const_mul _ b1, lintegral_const_mul _ b2, setLIntegral_const]
    _ ≤ 2 ^ p * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * 2 ^ p *
          (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 u, modN μ p G (s • h) ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        refine add_le_add (add_le_add le_rfl ?_) le_rfl
        rw [mul_assoc (2 ^ p * 2 ^ p) (c ^ p), mul_assoc (2 ^ p * 2 ^ p) (2 ^ p)]
        refine mul_le_mul_right ?_ _
        refine (mul_le_mul_right (rem_le μ hp hG hR u) _).trans ?_
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, hc,
          ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hu.ne']
        simp
    _ ≤ (2 ^ p * 2 ^ p * 2 ^ p) * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * 2 ^ p *
          (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 u, modN μ p G (s • h) ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        gcongr
        exact le_mul_of_one_le_left zero_le (one_le_mul h2p h2p)
    _ = _ := by rw [osc]; ring

lemma near [Nontrivial X] (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G → ∀ K κ : ℕ, K ≤ κ →
      energy μ p (Module.finrank ℝ X + a) (rr κ) (PG ψ G) ≤
        C * (energy μ p (Module.finrank ℝ X + a) (rr κ) G + TT μ p a ψ G K +
          ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ * ∫⁻ x, ‖G x‖ₑ ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC, hsc⟩ := scales hp ha
  set n := Module.finrank ℝ X with hn
  set b : ℝ := n + a with hbdef
  have hb0 : 0 < b := by positivity
  have hb : (Module.finrank ℝ X : ℝ) ≤ b := by linarith
  set β := μ (ball (0 : X) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  set A : ℝ≥0∞ := 2 ^ a with hA
  set c8 : ℝ≥0∞ := 2 ^ p * 2 ^ p * 2 ^ p with hc8
  have h2pt := two_rpow_ne_top p
  have hc8t : c8 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top h2pt h2pt) h2pt
  set g := 2 * geo ((2 : ℝ≥0∞) ^ b) with hg
  have hgt : g ≠ ∞ := ENNReal.mul_ne_top (by simp) (geo_ne_top (one_lt_two_rpow hb0))
  have hB : (2 : ℝ≥0∞) ^ b = 2 ^ n * A := by
    rw [hbdef, ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_natCast]
  have hd : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  refine ⟨2 ^ b * c8 * (g + β * C), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top b) hc8t)
      (ENNReal.add_ne_top.2 ⟨hgt, ENNReal.mul_ne_top hβt hC⟩)
  intro ψ G hψ hG hR K κ hK
  set Gp := ∫⁻ x, ‖G x‖ₑ ^ p ∂μ with hGp
  set Q : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ with hQ
  let W : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, (‖G x‖ₑ * wt ψ G (rr k) x) ^ p ∂μ
  have hWm : ∀ k, Measurable fun x => (‖G x‖ₑ * wt ψ G (rr k) x) ^ p := fun k => by
    have := measurable_wt hψ hG (rr k)
    fun_prop
  have hEm : ∀ v : ℝ, MeasurableSet {x | ‖ψ x‖ ≤ v * ‖G x‖} := fun v =>
    measurableSet_le (by fun_prop) (by fun_prop)
  have hgm : ∀ v : ℝ, Measurable ({x | ‖ψ x‖ ≤ v * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p)) :=
    fun v => Measurable.indicator (by fun_prop) (hEm v)
  -- the weighted sum of the `W`
  have hWsum : ∑' j : ℕ, A ^ (κ + j) * W (κ + j) ≤ C * (TT μ p a ψ G K + Q * Gp) := by
    calc ∑' j : ℕ, A ^ (κ + j) * W (κ + j) =
          ∫⁻ x, ∑' j : ℕ, A ^ (κ + j) * (‖G x‖ₑ * wt ψ G (rr (κ + j)) x) ^ p ∂μ := by
          rw [lintegral_tsum fun j => ((hWm _).const_mul _).aemeasurable]
          congr 1; ext j
          rw [lintegral_const_mul _ (hWm _)]
      _ ≤ ∫⁻ x, C * (∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x +
            Q * ‖G x‖ₑ ^ p) ∂μ := by
          refine lintegral_mono fun x => ?_
          set ρ := ‖G x‖ₑ / ‖ψ x‖ₑ with hρ
          have e1 : ∑' j : ℕ, A ^ (κ + j) * (‖G x‖ₑ * wt ψ G (rr (κ + j)) x) ^ p =
              ‖G x‖ₑ ^ p * ∑' j : ℕ, A ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext j
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, wt, ofReal_rr]; ring
          have e2 : ∀ j : ℕ, ‖G x‖ₑ ^ p * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) ≤
              {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x := by
            intro j
            split_ifs with hj
            swap
            · simp
            rw [mul_one, Set.indicator_of_mem]
            change ‖ψ x‖ ≤ rr (K + j) * ‖G x‖
            by_cases hψ0 : ψ x = 0
            · rw [hψ0, norm_zero]; exact mul_nonneg (rr_pos _).le (norm_nonneg _)
            have h0 : ‖ψ x‖ₑ ≠ 0 := by simpa using hψ0
            rw [hρ, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl enorm_ne_top),
              one_mul, ← ofReal_rr, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (rr_pos _).le] at hj
            exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rr_pos _).le (norm_nonneg _))).1 hj
          rw [e1]
          calc _ ≤ ‖G x‖ₑ ^ p * (C * (∑' j : ℕ, A ^ (K + j) *
                (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) + Q)) := by
                gcongr; exact hsc ρ K κ hK
            _ = C * (∑' j : ℕ, A ^ (K + j) * (‖G x‖ₑ ^ p *
                (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0)) + Q * ‖G x‖ₑ ^ p) := by
                have : ∑' j : ℕ, A ^ (K + j) * (‖G x‖ₑ ^ p *
                    (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0)) = ‖G x‖ₑ ^ p *
                    ∑' j : ℕ, A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) := by
                  rw [← ENNReal.tsum_mul_left]
                  congr 1; ext j; ring
                rw [this]; ring
            _ ≤ _ := by
                gcongr with j
                exact e2 j
      _ = _ := by
          have m1 : Measurable fun x => ∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x :=
            Measurable.tsum fun j => (hgm _).const_mul _
          have m2 : Measurable fun x => ‖G x‖ₑ ^ p := by fun_prop
          rw [lintegral_const_mul C (f := fun x => ∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x +
            Q * ‖G x‖ₑ ^ p) (m1.add (m2.const_mul _)),
            lintegral_add_right _ (m2.const_mul _), lintegral_const_mul _ m2,
            lintegral_tsum fun j => ((hgm _).const_mul _).aemeasurable]
          congr 3; ext j
          rw [lintegral_const_mul _ (hgm _)]; rfl
  have hF := measurable_modN (p := p) μ (measurable_PG hψ hG)
  calc _ ≤ 2 ^ b * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (κ + j) *
        ∫⁻ h in ball 0 (rr (κ + j)), modN μ p (PG ψ G) h ∂μ := ball_le_sum μ hb0 κ hF
    _ ≤ 2 ^ b * ∑' j : ℕ, (c8 * (((2 : ℝ≥0∞) ^ b) ^ (κ + j) * osc μ p G (rr (κ + j))) +
        c8 * β * (A ^ (κ + j) * W (κ + j))) := by
        gcongr with j
        refine (mul_le_mul_right (near_one μ hp hψ hG hR (rr_pos _)) _).trans (le_of_eq ?_)
        rw [ball_rr, hB, ← hn]
        calc _ = c8 * ((2 ^ n * A) ^ (κ + j) * osc μ p G (rr (κ + j))) +
              (2 ^ n * 2⁻¹ ^ n) ^ (κ + j) * (c8 * β * (A ^ (κ + j) * W (κ + j))) := by ring
          _ = _ := by rw [hd]; simp
    _ ≤ 2 ^ b * (c8 * (g * energy μ p b (rr κ) G) +
        c8 * β * (C * (TT μ p a ψ G K + Q * Gp))) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        gcongr
        exact osc_sum μ hp hb0 hb hG κ
    _ = 2 ^ b * c8 * (g * energy μ p b (rr κ) G + β * C * (TT μ p a ψ G K + Q * Gp)) := by ring
    _ ≤ 2 ^ b * c8 * ((g + β * C) * energy μ p b (rr κ) G +
          (g + β * C) * (TT μ p a ψ G K + Q * Gp)) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring

lemma exists_small {c ε : ℝ≥0∞} (hc : c ≠ ∞) (hε : 0 < ε) : ∃ η : ℝ≥0∞, 0 < η ∧ c * η ≤ ε := by
  refine ⟨ε / (c + 1), ENNReal.div_pos hε.ne' (by simp [hc]), ?_⟩
  calc c * (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) := by gcongr; exact le_self_add
    _ ≤ ε := ENNReal.mul_div_le

section add
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

lemma lp_add_le {p : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ p ∂μ ≤ 2 ^ p * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ + ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) hp0).trans (add_rpow_le hp _ _)

lemma modN_add_le {p : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) (h : X) :
    modN μ p (fun x => f x + g x) h ≤ 2 ^ p * (modN μ p f h + modN μ p g h) := by
  unfold modN
  refine le_trans (le_of_eq ?_) (lp_add_le μ hp (f := fun x => f (x + h) - f x)
    (g := fun x => g (x + h) - g x) (by fun_prop))
  congr 1; ext x; rw [add_sub_add_comm]

lemma modN_le {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f) (h : X) :
    modN μ p f h ≤ 2 ^ p * 2 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  unfold modN
  have h1 := lp_add_le μ hp (f := fun x => f (x + h)) (g := fun x => - f x) (by fun_prop)
  have h2 : ∫⁻ x, ‖f (x + h)‖ₑ ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
    lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ p) h
  simp only [h2, enorm_neg, ← sub_eq_add_neg] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- Full energy. -/
noncomputable def tot (p b : ℝ) (f : X → V) : ℝ≥0∞ := ∫⁻ h, ‖h‖ₑ ^ (-b) * modN μ p f h ∂μ

lemma energy_le_tot (p b r : ℝ) (f : X → V) : energy μ p b r f ≤ tot μ p b f :=
  setLIntegral_le_lintegral _ _

lemma tot_add_le {p b : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    tot μ p b (fun x => f x + g x) ≤ 2 ^ p * (tot μ p b f + tot μ p b g) := by
  unfold tot
  have hm := measurable_modN (p := p) μ hf
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (modN_add_le μ hp hf x) _).trans (le_of_eq ?_)
  ring

lemma lp_self {p : ℝ} (hp : 1 ≤ p) (f : X → V) : ∫⁻ x, ‖f x - f x‖ₑ ^ p ∂μ = 0 := by
  simp [show 0 < p by linarith]

lemma tot_self {p b : ℝ} (hp : 1 ≤ p) (f : X → V) : tot μ p b (fun x => f x - f x) = 0 := by
  simp [tot, modN, show 0 < p by linarith]

lemma energy_add_le {p b r : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    energy μ p b r (fun x => f x + g x) ≤ 2 ^ p * (energy μ p b r f + energy μ p b r g) := by
  unfold energy
  have hm := measurable_modN (p := p) μ hf
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (modN_add_le μ hp hf x) _).trans (le_of_eq ?_)
  ring

lemma far_const {b r : ℝ} (hb : (Module.finrank ℝ X : ℝ) < b) (hr : 0 < r) :
    ∫⁻ h in (ball (0 : X) r)ᶜ, ‖h‖ₑ ^ (-b) ∂μ ≠ ∞ := by
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  have h1 := finite_integral_one_add_norm (μ := μ) (E := X) hb
  have hc : ENNReal.ofReal ((r / (1 + r)) ^ (-b)) ≠ ∞ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc h1.ne) ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine (setLIntegral_mono' measurableSet_ball.compl fun h hh => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hh' : r ≤ ‖h‖ := by simpa using hh
  have hpos : 0 < ‖h‖ := hr.trans_le hh'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma tot_le {p b r : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f) :
    tot μ p b f ≤ energy μ p b r f +
      (∫⁻ h in (ball (0 : X) r)ᶜ, ‖h‖ₑ ^ (-b) ∂μ) * (2 ^ p * 2 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by
  unfold tot energy
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : X)) (ε := r))]
  gcongr
  rw [← lintegral_mul_const _ (by fun_prop)]
  exact lintegral_mono fun h => mul_le_mul_right (modN_le μ hp hf h) _

end add

lemma energy_tendsto {p b : ℝ} {G : X → X →L[ℝ] ℂ} [Nontrivial X]
    (hE : energy μ p b (rr 0) G ≠ ∞) :
    Tendsto (fun k => energy μ p b (rr k) G) atTop (𝓝 0) := by
  set Φ : X → ℝ≥0∞ := (ball (0 : X) (rr 0)).indicator fun h => ‖h‖ₑ ^ (-b) * modN μ p G h with hΦ
  have h1 : ∫⁻ h, Φ h ∂μ ≠ ∞ := by
    rw [hΦ, lintegral_indicator measurableSet_ball]; exact hE
  have h2 : Tendsto (μ ∘ fun k : ℕ => ball (0 : X) (rr k)) atTop (𝓝 0) := by
    have h3 : ∀ k, (μ ∘ fun k : ℕ => ball (0 : X) (rr k)) k =
        (2⁻¹ ^ Module.finrank ℝ X) ^ k * μ (ball 0 1) := fun k => ball_rr μ k
    have h4 : (2⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ X < 1 :=
      pow_lt_one₀ zero_le (by simp) Module.finrank_pos.ne'
    have h5 := ENNReal.Tendsto.mul_const (b := μ (ball (0 : X) 1))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h4) (Or.inr measure_ball_lt_top.ne)
    rw [zero_mul] at h5
    exact h5.congr fun k => (h3 k).symm
  have h6 := tendsto_setLIntegral_zero h1 h2
  refine h6.congr fun k => ?_
  refine setLIntegral_congr_fun measurableSet_ball fun h hh => ?_
  exact Set.indicator_of_mem (ball_subset_ball (rr_anti (Nat.zero_le k)) hh) _

lemma TT_anti (p a : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Antitone (TT μ p a ψ G) := by
  intro K κ hK
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hK
  unfold TT
  simp only [add_assoc]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i)
    (fun j : ℕ => ((2 : ℝ≥0∞) ^ a) ^ (K + j) * massU μ p ψ G (rr (K + j)))

/-- Uniform smallness of the fine scales along a convergent sequence. -/
lemma fine_scales [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hG' : Measurable G')
    (hR : ∀ n, Rem μ (ψ n) (G n)) (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : energy μ p (Module.finrank ℝ X + a) (rr 0) G' ≠ ∞)
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => tot μ p (Module.finrank ℝ X + a) (fun x => G n x - G' x)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κ : ℕ, ∀ᶠ n in atTop,
      energy μ p (Module.finrank ℝ X + a) (rr κ) (PG (ψ n) (G n)) ≤ ε := by
  obtain ⟨q, C, hC, hT⟩ := T_bounds (X := X) μ p a hp ha0 ha
  obtain ⟨C', hC', hnear⟩ := near (X := X) μ p a hp ha0 ha
  set b : ℝ := Module.finrank ℝ X + a with hb
  set c2 : ℝ≥0∞ := 2 ^ p with hc2
  have hc2t : c2 ≠ ∞ := two_rpow_ne_top p
  set d1 : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ with hd1
  set d2 : ℕ → ℝ≥0∞ := fun n => tot μ p b (fun x => G n x - G' x) with hd2
  set Gp := ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ with hGpd
  have hGn : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ ≤ c2 * (d1 n + Gp) := fun n => by
    have := lp_add_le μ hp (f := fun x => G n x - G' x) (g := G') (by fun_prop)
    simpa using this
  have hEn : ∀ n k, energy μ p b (rr k) (G n) ≤ c2 * (d2 n + energy μ p b (rr k) G') :=
    fun n k => by
    have := energy_add_le μ (b := b) (r := rr k) hp (f := fun x => G n x - G' x) (g := G')
      (by fun_prop)
    simp only [sub_add_cancel] at this
    refine this.trans ?_
    gcongr
    exact energy_le_tot μ _ _ _ _
  have hE' := energy_tendsto μ hE
  set L : ℕ → ℝ≥0∞ := fun K => limsup (fun n => TT μ p a (ψ n) (G n) K) atTop with hL
  have hLanti : Antitone L := fun i j hij =>
    limsup_le_limsup (Eventually.of_forall fun n => TT_anti μ p a (ψ n) (G n) hij)
  have hL0 : L 0 ≠ ∞ := by
    have hd1' : ∀ᶠ n in atTop, d1 n ≤ 1 := (ENNReal.tendsto_nhds_zero.1 h1) 1 one_pos
    have hd2' : ∀ᶠ n in atTop, d2 n ≤ 1 := (ENNReal.tendsto_nhds_zero.1 h2) 1 one_pos
    have hBt : C * (c2 * (1 + Gp) + c2 * (1 + energy μ p b (rr 0) G')) ≠ ∞ := by
      refine ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) <;>
      refine ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, by assumption⟩)
    refine ne_top_of_le_ne_top hBt (limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards [hd1', hd2'] with n hn1 hn2
    have h3 : ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ ≤ c2 * (1 + Gp) := (hGn n).trans (by gcongr)
    have h4 : energy μ p b (rr 0) (G n) ≤ c2 * (1 + energy μ p b (rr 0) G') :=
      (hEn n 0).trans (by gcongr)
    refine ((hT (ψ n) (G n) (hψ n) (hG n) (hR n)).2 ?_).trans (by gcongr)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, hGp⟩)) h3
  have hLrec : ∀ K, L (K + q) ≤ C * (c2 * energy μ p b (rr K) G') + 2⁻¹ * L K := by
    intro K
    have h3 : Tendsto (fun n => C * (c2 * d2 n)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h2 (Or.inr hc2t))
        (Or.inr hC)
      simpa using this
    calc L (K + q) ≤ limsup ((fun n => C * (c2 * d2 n)) +
          (fun n => C * (c2 * energy μ p b (rr K) G') + 2⁻¹ * TT μ p a (ψ n) (G n) K)) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
          refine ((hT (ψ n) (G n) (hψ n) (hG n) (hR n)).1 K).trans ?_
          rw [Pi.add_apply, ← add_assoc, ← mul_add, ← mul_add]
          gcongr
          exact hEn n K
      _ = _ := by
          rw [ENNReal.limsup_add_of_left_tendsto_zero h3,
            limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault),
            ENNReal.limsup_const_mul_of_ne_top (by simp)]
  have hLt := tendsto_atTop_iInf hLanti
  have hV0 : ⨅ K, L K = 0 := by
    have hVt : ⨅ K, L K ≠ ∞ := ((iInf_le L 0).trans_lt hL0.lt_top).ne
    have hVle : ⨅ K, L K ≤ 0 + 2⁻¹ * ⨅ K, L K := by
      have h4 : Tendsto (fun K => C * (c2 * energy μ p b (rr K) G')) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hE' (Or.inr hc2t))
          (Or.inr hC)
        simpa using this
      exact le_of_tendsto_of_tendsto (hLt.comp (tendsto_add_atTop_nat q))
        (h4.add (ENNReal.Tendsto.const_mul hLt (Or.inr (by simp)))) (Eventually.of_forall hLrec)
    simpa using half_absorb hVt hVle
  -- choice of the parameters
  obtain ⟨η, hη, hηε⟩ := exists_small (c := C' * (c2 * 2 + 1 + 1))
    (ENNReal.mul_ne_top hC' (by finiteness)) hε
  obtain ⟨K, hK⟩ : ∃ K, L K < η := by
    rw [hV0] at hLt
    exact (hLt.eventually (gt_mem_nhds hη)).exists
  have hTK : ∀ᶠ n in atTop, TT μ p a (ψ n) (G n) K < η := eventually_lt_of_limsup_lt hK
  have hD1 : (2 : ℝ≥0∞) ^ (a - p) < 1 := by
    rw [show a - p = -(p - a) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by linarith))
  have hQ : Tendsto (fun κ : ℕ => c2 ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ * (c2 * (1 + Gp))) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := c2 * (1 + Gp)) (ENNReal.Tendsto.const_mul (a := c2 ^ K)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hD1) (Or.inr (ENNReal.pow_ne_top hc2t)))
      (Or.inr (ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, hGp⟩)))
    simpa using this
  obtain ⟨κ, ⟨hκ1, hκ2⟩, hκK⟩ := (((ENNReal.tendsto_nhds_zero.1 hQ η hη).and
    (ENNReal.tendsto_nhds_zero.1 hE' η hη)).and (eventually_ge_atTop K)).exists
  refine ⟨κ, ?_⟩
  filter_upwards [hTK, (ENNReal.tendsto_nhds_zero.1 h1) 1 one_pos,
    (ENNReal.tendsto_nhds_zero.1 h2) η hη] with n hn1 hn2 hn3
  refine ((hnear (ψ n) (G n) (hψ n) (hG n) (hR n) K κ hκK).trans ?_).trans hηε
  rw [mul_assoc C']
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ c2 * (η + η) + η + η := by
        refine add_le_add (add_le_add ?_ hn1.le) ?_
        · exact (hEn n κ).trans (by gcongr)
        · refine le_trans ?_ hκ1
          gcongr
          exact (hGn n).trans (by gcongr)
    _ = _ := by ring

theorem core_conv [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hψ' : Measurable ψ')
    (hG' : Measurable G')
    (hR : ∀ n, Rem μ (ψ n) (G n)) (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : tot μ p (Module.finrank ℝ X + a) G' ≠ ∞)
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => tot μ p (Module.finrank ℝ X + a) (fun x => G n x - G' x)) atTop (𝓝 0))
    (h3 : Tendsto (fun n => ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => tot μ p (Module.finrank ℝ X + a)
      (fun x => PG (ψ n) (G n) x - PG ψ' G' x)) atTop (𝓝 0) := by
  set b : ℝ := Module.finrank ℝ X + a with hb
  have hE0 : energy μ p b (rr 0) G' ≠ ∞ := ne_top_of_le_ne_top hE (energy_le_tot μ _ _ _ _)
  have hc2t : (2 : ℝ≥0∞) ^ p ≠ ∞ := two_rpow_ne_top p
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_small (c := 2 ^ p * 2 + 1) (by finiteness) hε
  obtain ⟨κ1, hκ1⟩ := fine_scales μ hp ha0 ha hψ hG hG' hR hGp hE0 h1 h2 hη
  obtain ⟨κ2, hκ2⟩ := fine_scales μ hp ha0 ha (ψ := fun _ => ψ') (G := fun _ => G') (G' := G')
    (fun _ => hψ') (fun _ => hG') hG' (fun _ => hR') hGp hE0
    (by simpa only [lp_self μ hp] using tendsto_const_nhds)
    (by simpa only [tot_self μ hp] using tendsto_const_nhds) hη
  obtain ⟨_, hκ2⟩ := hκ2.exists
  set κ := max κ1 κ2 with hκ
  have hfar : (∫⁻ h in (ball (0 : X) (rr κ))ᶜ, ‖h‖ₑ ^ (-b) ∂μ) * (2 ^ p * 2) ≠ ∞ :=
    ENNReal.mul_ne_top (far_const μ (by linarith) (rr_pos κ)) (by finiteness)
  obtain ⟨θ, hθ, hθη⟩ := exists_small hfar hη
  filter_upwards [hκ1, (ENNReal.tendsto_nhds_zero.1 h3) θ hθ] with n hn1 hn2
  have m1 := measurable_PG (hψ n) (hG n)
  have m2 := measurable_PG hψ' hG'
  refine le_trans ?_ hηε
  refine (tot_le μ (r := rr κ) hp (m1.sub m2)).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ ?_
  · have h4 := energy_add_le μ (b := b) (r := rr κ) hp (f := PG (ψ n) (G n))
      (g := fun x => - PG ψ' G' x) m1
    have h5 : energy μ p b (rr κ) (fun x => - PG ψ' G' x) = energy μ p b (rr κ) (PG ψ' G') := by
      unfold energy modN
      congr 1; ext h; congr 2; ext x
      rw [← neg_sub_neg, neg_neg, neg_neg, ← enorm_neg]; congr 2; abel
    simp only [← sub_eq_add_neg] at h4
    rw [h5] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
    calc _ ≤ η + η := add_le_add ((energy_mono μ p b _ (le_max_left _ _)).trans hn1)
          ((energy_mono μ p b _ (le_max_right _ _)).trans hκ2)
      _ = _ := by ring
  · refine le_trans ?_ hθη
    rw [mul_assoc (∫⁻ h in _, _ ∂μ)]
    gcongr
    exact hn2

lemma enorm_PG_le (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (x : X) : ‖PG ψ G x‖ₑ ≤ ‖G x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [PG, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)

theorem core_fin [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ} (hψ' : Measurable ψ') (hG' : Measurable G')
    (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : tot μ p (Module.finrank ℝ X + a) G' ≠ ∞) :
    tot μ p (Module.finrank ℝ X + a) (PG ψ' G') ≠ ∞ := by
  obtain ⟨κ, hκ⟩ := fine_scales μ hp ha0 ha (ψ := fun _ => ψ') (G := fun _ => G') (G' := G')
    (fun _ => hψ') (fun _ => hG') hG' (fun _ => hR') hGp
    (ne_top_of_le_ne_top hE (energy_le_tot μ _ _ _ _))
    (by simpa only [lp_self μ hp] using tendsto_const_nhds)
    (by simpa only [tot_self μ hp] using tendsto_const_nhds) one_pos
  obtain ⟨_, hκ⟩ := hκ.exists
  refine ne_top_of_le_ne_top ?_ (tot_le μ (r := rr κ) hp (measurable_PG hψ' hG'))
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (by simp) hκ, ?_⟩
  refine ENNReal.mul_ne_top (far_const μ (by linarith) (rr_pos κ)) ?_
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top p) (by simp)) ?_
  refine ne_top_of_le_ne_top hGp (lintegral_mono fun x => ?_)
  exact ENNReal.rpow_le_rpow (enorm_PG_le ψ' G' x) (by linarith)

section transl
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

lemma lint_eq_eLpNorm {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) (by simp) hf,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one]

lemma modN_tendsto {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f)
    (hfp : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞) : Tendsto (modN μ p f) (𝓝 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hfs : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  set P : ℝ≥0∞ := ENNReal.ofReal p with hP
  haveI : Fact (1 ≤ P) := ⟨by rw [hP]; simpa using hp⟩
  have hmem : MemLp f P μ := by
    change eLpNorm f P μ < ⊤
    rw [lint_eq_eLpNorm μ hp hfs] at hfp
    exact lt_top_iff_ne_top.2 fun h => hfp (by rw [h, ENNReal.top_rpow_of_pos hp0])
  let g : X → C(X, X) := fun h => ⟨fun x => x + h, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : X × X => z.2 + z.1
    fun_prop
  have hgm : ∀ h, MeasurePreserving (g h) μ μ := fun h => measurePreserving_add_right μ h
  have hc := (continuous_const (y := hmem.toLp f)).compMeasurePreservingLp hg hgm (by simp [hP])
  have h1 := (hc.tendsto 0)
  rw [tendsto_iff_edist_tendsto_0] at h1
  have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos hp0] at h2
  refine h2.congr fun h => ?_
  have h0 : Lp.compMeasurePreserving (g 0) (hgm 0) (hmem.toLp f) = hmem.toLp f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (hgm 0)).trans ?_
    refine Eventually.of_forall fun x => ?_
    simp [g]
  simp only [Function.comp]
  rw [h0, modN, lint_eq_eLpNorm μ hp
    (f := fun x => f (x + h) - f x) (by fun_prop), Lp.edist_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  have e1 := Lp.coeFn_compMeasurePreserving (hmem.toLp f) (hgm h)
  have e2 := hmem.coeFn_toLp
  have e3 := (hgm h).quasiMeasurePreserving.ae e2
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  simp only [Pi.sub_apply]
  rw [h1, h2]
  simp only [Function.comp]
  rw [h3]
  rfl

end transl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma enorm_clm_zero {l : X →L[ℝ] ℂ} (h : l = 0) : ‖l‖ₑ = 0 := by
  rw [← ofReal_norm, h, norm_zero, ENNReal.ofReal_zero]

lemma dct_aux {p : ℝ} (hp0 : 0 < p) {D : ℕ → X → ℂ} {g : X → ℝ≥0∞} (hD : ∀ n, Measurable (D n))
    (hg : Measurable g) (hgp : ∫⁻ x, g x ^ p ∂μ ≠ ∞) (hb : ∀ n x, ‖D n x‖ ≤ 2)
    (hlim : ∀ᵐ x ∂μ, g x = 0 ∨ Tendsto (fun n => ‖D n x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, (‖D n x‖ₑ * g x) ^ p ∂μ) atTop (𝓝 0) := by
  have h2 : ∫⁻ x, (2 * g x) ^ p ∂μ ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (two_rpow_ne_top p)]
    exact ENNReal.mul_ne_top (two_rpow_ne_top p) hgp
  have h4 : Tendsto (fun n => ∫⁻ x, (‖D n x‖ₑ * g x) ^ p ∂μ) atTop
      (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => (2 * g x) ^ p) ?_ ?_ h2 ?_
    · intro n
      exact (((hD n).enorm).mul hg).pow_const _
    · intro n
      refine Eventually.of_forall fun x => ?_
      dsimp only
      gcongr
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hb n x)).trans (by simp)
    · filter_upwards [hlim, ae_lt_top' (by fun_prop) hgp] with x hx hx'
      have hgt : g x ≠ ∞ := fun h => by
        rw [h, ENNReal.top_rpow_of_pos hp0] at hx'; exact lt_irrefl _ hx'
      rcases hx with h | h
      · simp only [h, mul_zero, ENNReal.zero_rpow_of_pos hp0]
        exact tendsto_const_nhds
      · have h8 : Tendsto (fun n => ‖D n x‖ₑ) atTop (𝓝 0) := by
          simp_rw [← ofReal_norm]
          simpa using ENNReal.tendsto_ofReal h
        have h8' : Tendsto (fun n => ‖D n x‖ₑ * g x) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.mul_const h8 (Or.inr hgt)
        have h9 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h8'
        rw [ENNReal.zero_rpow_of_pos hp0] at h9
        exact h9
  simpa using h4

set_option maxHeartbeats 1000000 in
theorem core_lp {p : ℝ} (hp : 1 ≤ p)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hψ' : Measurable ψ')
    (hG' : Measurable G') (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (h0 : Tendsto (fun n => ∫⁻ x, ‖ψ n x - ψ' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hvan := vanish μ hp hψ' hG' hR' hGp (modN_tendsto μ hp hG' hGp)
  let P : (X → ℂ) → X → ℂ := fun ψ x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ)
  have hPm : ∀ {ψ : X → ℂ}, Measurable ψ → Measurable (P ψ) := fun {ψ} hψ => by
    refine Measurable.div ?_ ?_
    · exact Complex.continuous_conj.measurable.comp hψ
    · exact Complex.measurable_ofReal.comp hψ.norm
  let e : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, (‖P (ψ n) x - P ψ' x‖ₑ * ‖G' x‖ₑ) ^ p ∂μ
  have hle : ∀ n, ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ ≤
      2 ^ p * (∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ + e n) := by
    intro n
    have hGn := hG n
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
    refine lintegral_mono fun x => ?_
    refine le_trans ?_ (add_rpow_le hp _ _)
    gcongr
    have h2 : ‖PG (ψ n) (G n) x - PG ψ' G' x‖ ≤
        ‖G n x - G' x‖ + ‖P (ψ n) x - P ψ' x‖ * ‖G' x‖ := by
      have : PG (ψ n) (G n) x - PG ψ' G' x =
          P (ψ n) x • (G n x - G' x) + (P (ψ n) x - P ψ' x) • G' x := by
        simp only [PG, P]; module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have he : Tendsto e atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hm : TendstoInMeasure μ (fun n => ψ (ns n)) atTop ψ' := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simpa using hp0)
      have h3 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp (h0.comp hns)
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
      refine h3.congr fun n => ?_
      have := (hψ (ns n)).sub hψ'
      simp only [Function.comp]
      rw [lint_eq_eLpNorm μ hp (f := fun x => ψ (ns n) x - ψ' x) this.aestronglyMeasurable,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      rfl
    obtain ⟨ms, _, hms⟩ := hm.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    refine dct_aux μ hp0 (D := fun n x => P (ψ (ns (ms n))) x - P ψ' x) (g := fun x => ‖G' x‖ₑ)
      (fun n => (hPm (hψ (ns (ms n)))).sub (hPm hψ')) hG'.enorm hGp (fun n x => ?_) ?_
    · refine (norm_sub_le _ _).trans ?_
      linarith [unit_le (ψ (ns (ms n)) x), unit_le (ψ' x)]
    · filter_upwards [hvan, hms] with x hx1 hx2
      by_cases hx : ψ' x = 0
      · left; exact enorm_clm_zero (hx1 hx)
      · right
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => unit_diff _ _ hx) ?_
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hx2).const_mul 2 |>.div_const ‖ψ' x‖
        rw [mul_zero, zero_div] at this
        exact this
  have h5 := ENNReal.Tendsto.const_mul (h1.add he) (Or.inr (two_rpow_ne_top p))
  rw [add_zero, mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) hle

/-- Weak gradient, operator valued. -/
def WG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop :=
  LocallyIntegrable ψ μ ∧ LocallyIntegrable G μ ∧
    ∀ φ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ v : X,
      ∫ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * ψ x ∂μ = - ∫ x, ((φ x : ℝ) : ℂ) * G x v ∂μ

lemma line_lint {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (h : X) (R : ℝ) :
    ∫⁻ x in ball 0 R, (∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ) ∂μ ≤
      ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
  have hm : Measurable fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
          ← lintegral_add_right_eq_self (μ := μ)
            ((ball (0 : X) (R + ‖h‖)).indicator fun x => ‖G x‖ₑ) (s • h)]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ ball (0 : X) R
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
          rw [mem_ball_zero_iff] at hx ⊢
          have : ‖s • h‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2
          linarith [norm_add_le x (s • h)]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
    _ = _ := by simp

lemma lint_ball_lt_top {F : Type*} [NormedAddCommGroup F] {f : X → F}
    (hf : LocallyIntegrable f μ) (R : ℝ) : ∫⁻ x in ball 0 R, ‖f x‖ₑ ∂μ < ∞ :=
  ((hf.integrableOn_isCompact (isCompact_closedBall (0 : X) R)).mono_set ball_subset_closedBall).2

lemma support_ball {φ : X → ℝ} (h : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ ball (0 : X) R → φ x = 0 := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_ball (0 : X)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  by_contra hc
  exact hx (ball_subset_ball (le_max_left _ _) (hR (subset_tsupport φ hc)))

lemma line_integrable {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (hGi : LocallyIntegrable G μ)
    (h : X) : ∀ᵐ x ∂μ, IntegrableOn (fun s : ℝ => G (x + s • h)) (Icc 0 1) := by
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ ball (0 : X) n →
      ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ < ∞ := by
    intro n
    rw [← ae_restrict_iff' measurableSet_ball]
    have hm : Measurable fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ := by fun_prop
    exact ae_lt_top hm.lintegral_prod_right'
      ((line_lint μ hG h n).trans_lt (lint_ball_lt_top μ hGi _)).ne
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨(by fun_prop : Measurable fun s : ℝ => G (x + s • h)).aestronglyMeasurable,
    hx n (mem_ball_zero_iff.2 hn)⟩

lemma ftc {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (hW : WG μ ψ G) (h : X) :
    ∀ᵐ x ∂μ, ψ (x + h) - ψ x = ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h := by
  obtain ⟨hψi, hGi, hw⟩ := hW
  have hmG : Measurable fun z : X × ℝ => G (z.1 + z.2 • h) h :=
    (ContinuousLinearMap.apply ℝ ℂ h).continuous.measurable.comp (by fun_prop)
  -- local integrability
  have hl1 : LocallyIntegrable (fun x => ψ (x + h) - ψ x) μ := by
    refine LocallyIntegrable.sub ?_ hψi
    have := (locallyIntegrable_map_homeomorph (Homeomorph.addRight h) (f := ψ) (μ := μ)).1
    rw [show Measure.map (Homeomorph.addRight h) μ = μ from map_add_right_eq_self μ h] at this
    exact this hψi
  have hfin : ∀ R : ℝ, ∫⁻ x in ball 0 R, (∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) h‖ₑ) ∂μ < ∞ := by
    intro R
    calc _ ≤ ∫⁻ x in ball 0 R, (‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_mono fun s => ?_
          rw [mul_comm]
          exact (G (x + s • h)).le_opENorm h
      _ ≤ ‖h‖ₑ * ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
          rw [lintegral_const_mul]
          · exact mul_le_mul_right (line_lint μ hG h R) _
          · exact Measurable.lintegral_prod_right' (f := fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ)
              (by fun_prop)
      _ < ∞ := ENNReal.mul_lt_top enorm_lt_top (lint_ball_lt_top μ hGi _)
  have hl2 : LocallyIntegrable (fun x => ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h) μ := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : X)
    refine IntegrableOn.mono_set ?_ hR
    refine ⟨(hmG.stronglyMeasurable.integral_prod_right').aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hfin R)
    exact enorm_integral_le_lintegral_enorm _
  refine ae_eq_of_integral_contDiff_smul_eq hl1 hl2 fun φ hφ hφc => ?_
  obtain ⟨R, hR0, hR⟩ := support_ball hφc
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨Cd, hCd⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hdc
  have hd0 : ∀ x, x ∉ ball (0 : X) (R + 1) → fderiv ℝ φ x = 0 := by
    intro x hx
    have : φ =ᶠ[𝓝 x] fun _ => 0 := by
      have hx' : x ∈ (closedBall (0 : X) R)ᶜ := by
        simp only [mem_ball_zero_iff, not_lt, mem_compl_iff, mem_closedBall_zero_iff, not_le] at *
        linarith
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      exact hR y fun hc => hy (ball_subset_closedBall hc)
    rw [this.fderiv_eq]; simp
  -- first Fubini
  have hint1 : Integrable (fun z : X × ℝ => ((φ z.1 : ℝ) : ℂ) * G (z.1 + z.2 • h) h)
      (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have hm : Measurable fun z : X × ℝ => ((φ z.1 : ℝ) : ℂ) * G (z.1 + z.2 • h) h :=
      (Complex.measurable_ofReal.comp (hφ.continuous.measurable.comp measurable_fst)).mul hmG
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    calc _ ≤ ∫⁻ x, (ball (0 : X) R).indicator (fun x => ENNReal.ofReal Cφ *
          ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) h‖ₑ) x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : X) R
          · rw [Set.indicator_of_mem hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun s => ?_
            rw [enorm_mul]
            gcongr
            rw [← ofReal_norm, Complex.norm_real]
            exact ENNReal.ofReal_le_ofReal (hCφ x)
          · simp [hR x hx]
      _ < ∞ := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin R)
  -- second Fubini
  have hint2 : Integrable (fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) * ψ z.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) := by
    have hc : Continuous fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) := by fun_prop
    have hm : Measurable fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) * ψ z.2 :=
      hc.measurable.mul (hψ.comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Cd * ‖h‖) *
          ∫⁻ x in ball 0 (R + 1 + ‖h‖), ‖ψ x‖ₑ ∂μ := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : X) (R + 1 + ‖h‖)
          · rw [Set.indicator_of_mem hx, enorm_mul]
            gcongr
            rw [← ofReal_norm, Complex.norm_real]
            exact ENNReal.ofReal_le_ofReal (((fderiv ℝ φ _).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (hCd _) (norm_nonneg _)))
          · have : x - s • h ∉ ball (0 : X) (R + 1) := by
              rw [mem_ball_zero_iff, not_lt] at hx ⊢
              have h1 : ‖s • h‖ ≤ ‖h‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
                exact mul_le_of_le_one_left (norm_nonneg _) hs.2
              linarith [norm_sub_norm_le x (s • h)]
            simp [hd0 _ this]
      _ < ∞ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lint_ball_lt_top μ hψi _)) (by simp)
  have hφm : ∀ s : ℝ, ∫ x, ((φ x : ℝ) : ℂ) * G (x + s • h) h ∂μ =
      - ∫ x, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x ∂μ := by
    intro s
    have h1 := hw (fun x => φ (x - s • h)) (hφ.comp (contDiff_id.sub contDiff_const))
      (hφc.comp_homeomorph (Homeomorph.subRight (s • h))) h
    have h2 : ∀ x, fderiv ℝ (fun x => φ (x - s • h)) x = fderiv ℝ φ (x - s • h) := fun x => by
      simp only [sub_eq_add_neg]
      exact fderiv_comp_add_right _
    have h3 : ∫ x, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x ∂μ =
        - ∫ x, ((φ (x - s • h) : ℝ) : ℂ) * G x h ∂μ := by
      rw [← h1]; congr 1; ext x; rw [h2]
    rw [h3, neg_neg, ← integral_add_right_eq_self (μ := μ)
      (fun x => ((φ (x - s • h) : ℝ) : ℂ) * G x h) (s • h)]
    simp only [add_sub_cancel_right]
  have hline : ∀ x, ∫ s in Icc (0 : ℝ) 1, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x =
      ((φ x - φ (x - h) : ℝ) : ℂ) * ψ x := by
    intro x
    rw [integral_mul_const]
    congr 1
    rw [integral_complex_ofReal]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => - φ (x - s • h))
        (fderiv ℝ φ (x - s • h) h) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => x - s • h) (-h) s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_sub x
      have h2 := ((hφ.differentiable (by simp)) (x - s • h)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 := h2.neg
      rw [map_neg, neg_neg] at h3
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; ring
  have hφψ : ∀ v : X, Integrable (fun x => ((φ (x + v) : ℝ) : ℂ) * ψ x) μ := by
    intro v
    have := hψi.integrable_smul_left_of_hasCompactSupport (g := fun x => φ (x + v)) (by fun_prop)
      (hφc.comp_homeomorph (Homeomorph.addRight v))
    simpa [Complex.real_smul] using this
  symm
  simp only [Complex.real_smul]
  calc ∫ x, (((φ x : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h) ∂μ =
        ∫ x, (∫ s in Icc (0 : ℝ) 1, ((φ x : ℝ) : ℂ) * G (x + s • h) h) ∂μ := by
        congr 1; ext x; rw [integral_const_mul]
    _ = ∫ s in Icc (0 : ℝ) 1, ∫ x, ((φ x : ℝ) : ℂ) * G (x + s • h) h ∂μ :=
        integral_integral_swap hint1
    _ = - ∫ s in Icc (0 : ℝ) 1, ∫ x, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x ∂μ := by
        rw [← integral_neg]; congr 1; ext s; exact hφm s
    _ = - ∫ x, (∫ s in Icc (0 : ℝ) 1, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x) ∂μ := by
        rw [integral_integral_swap hint2]
    _ = - ∫ x, ((φ x - φ (x - h) : ℝ) : ℂ) * ψ x ∂μ := by simp only [hline]
    _ = ∫ x, ((φ (x - h) : ℝ) : ℂ) * ψ x ∂μ - ∫ x, ((φ x : ℝ) : ℂ) * ψ x ∂μ := by
        rw [← integral_sub, ← integral_neg]
        · congr 1; ext x; push_cast; ring
        · simpa [sub_eq_add_neg] using hφψ (-h)
        · simpa using hφψ 0
    _ = ∫ x, ((φ x : ℝ) : ℂ) * ψ (x + h) ∂μ - ∫ x, ((φ x : ℝ) : ℂ) * ψ x ∂μ := by
        congr 1
        rw [← integral_add_right_eq_self (μ := μ) _ h]
        simp
    _ = _ := by
        rw [← integral_sub]
        · congr 1; ext x; ring
        · have := (hφψ (-h)).comp_add_right h
          simpa using this
        · simpa using hφψ 0

lemma WG.rem {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (hW : WG μ ψ G) : Rem μ ψ G := by
  intro h
  filter_upwards [ftc μ hψ hG hW h, line_integrable μ hG hW.2.1 h] with x h1 h2
  have h3 : IntegrableOn (fun s : ℝ => G (x + s • h) h) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ h).integrable_comp h2
  have h4 : ψ (x + h) - ψ x - G x h = ∫ s in Icc (0 : ℝ) 1, (G (x + s • h) - G x) h := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [integral_sub h3 (by simp), h1]; simp
  rw [h4]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_mono fun s => ?_
  rw [mul_comm]
  exact (G (x + s • h) - G x).le_opENorm h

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
  have e1 : ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ' x =
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [h1] with x hx; rw [hx]
  have e2 : ∫ x, ((φ x : ℝ) : ℂ) * g' i x = ∫ x, ((φ x : ℝ) : ℂ) * g i x := by
    refine integral_congr_ae ?_
    filter_upwards [h2 i] with x hx; rw [hx]
  rw [e1, e2, e]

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
  exact PiLp.norm_apply_le v i

lemma enorm_opG_rpow_le {p : ℝ} (hp : 1 ≤ p) (g : Fin d → E d → ℂ) (x : E d) :
    ‖opG g x‖ₑ ^ p ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ i, ‖g i x‖ₑ ^ p := by
  refine (ENNReal.rpow_le_rpow (enorm_opG_le g x) (by linarith)).trans ?_
  simpa using ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => ‖g i x‖ₑ) hp

lemma apply_single_enorm_le (l : E d →L[ℝ] ℂ) (i : Fin d) :
    ‖l (EuclideanSpace.single i 1)‖ₑ ≤ ‖l‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa using l.le_opNorm (EuclideanSpace.single i 1)

lemma locInt_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : V →L[ℝ] W) {f : E d → V} (hf : LocallyIntegrable f) :
    LocallyIntegrable (fun x => T (f x)) := by
  rw [locallyIntegrable_iff] at hf ⊢
  intro K hK
  exact T.integrable_comp (hf K hK)

lemma piece_locInt {f : E d → ℂ} (hf : LocallyIntegrable f) (i : Fin d) :
    LocallyIntegrable (fun x => ((EuclideanSpace.proj i : E d →L[ℝ] ℝ)).smulRight (f x)) := by
  have hT : (fun x => ((EuclideanSpace.proj i : E d →L[ℝ] ℝ)).smulRight (f x)) =
      fun x => (ContinuousLinearMap.smulRightL ℝ (E d) ℂ
        (EuclideanSpace.proj i : E d →L[ℝ] ℝ)) (f x) := by ext x v; simp
  rw [hT]
  exact locInt_comp _ hf

lemma sum_locInt {V : Type*} [NormedAddCommGroup V] {f : Fin d → E d → V}
    (h : ∀ i, LocallyIntegrable (f i)) : LocallyIntegrable (fun x => ∑ i, f i x) :=
  locallyIntegrable_finsetSum _ fun i _ => h i

lemma opG_locInt {g : Fin d → E d → ℂ} (h : ∀ i, LocallyIntegrable (g i)) :
    LocallyIntegrable (opG g) :=
  sum_locInt (f := fun i x => ((EuclideanSpace.proj i : E d →L[ℝ] ℝ)).smulRight (g i x))
    fun i => piece_locInt (h i) i

lemma IsWeakGrad.wg {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (h : IsWeakGrad ψ g) :
    WG volume ψ (opG g) := by
  refine ⟨h.1, ?_, fun φ hφ hc v => ?_⟩
  · exact opG_locInt fun i => (h.2 i).1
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
    rw [integral_finsetSum _ fun i _ =>
        (test_integrable h.1 (dtest_cont hφ _) (dtest_supp hc _)).const_mul _,
      integral_finsetSum _ fun i _ =>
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
  rw [← lintegral_finsetSum _ fun i _ => by have := hg i; fun_prop,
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
  rw [← lintegral_finsetSum _ fun i _ => by
      have := measurable_modN (p := p) volume (hg i); fun_prop,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
  refine lintegral_mono fun h => ?_
  refine (mul_le_mul_right (modN_opG_le hp hg h) _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

end bridge

section suff
variable {d : ℕ}

lemma tendsto_of_rpow {q : ℝ} (hq : 0 < q) {f : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n => f n ^ q) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

lemma tendsto_rpow {q : ℝ} (hq : 0 < q) {f : ℕ → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => f n ^ q) atTop (𝓝 0) := by
  have h3 := (ENNReal.continuous_rpow_const (y := q)).tendsto 0 |>.comp h
  rwa [ENNReal.zero_rpow_of_pos hq] at h3

lemma ne_top_of_rpow {q : ℝ} (hq : 0 < q) {x : ℝ≥0∞} (h : x ^ q ≠ ∞) : x ≠ ∞ := by
  rintro rfl; exact h (ENNReal.top_rpow_of_pos hq)

lemma tendsto_sq {f g : ℕ → ℝ≥0∞} (h : Tendsto g atTop (𝓝 0)) (hfg : ∀ n, f n ≤ g n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hfg

lemma tot_comp_le {p b : ℝ} (hp : 1 ≤ p) (F : E d → E d →L[ℝ] ℂ) (i : Fin d) :
    tot volume p b (fun x => F x (EuclideanSpace.single i 1)) ≤ tot volume p b F := by
  unfold tot modN
  refine lintegral_mono fun h => mul_le_mul_right (lintegral_mono fun x => ?_) _
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  rw [← ContinuousLinearMap.sub_apply]
  exact apply_single_enorm_le _ i

lemma lp_comp_le {p : ℝ} (hp : 1 ≤ p) (F : E d → E d →L[ℝ] ℂ) (i : Fin d) :
    ∫⁻ x, ‖F x (EuclideanSpace.single i 1)‖ₑ ^ p ≤ ∫⁻ x, ‖F x‖ₑ ^ p :=
  lintegral_mono fun x => ENNReal.rpow_le_rpow (apply_single_enorm_le _ i) (by linarith)

/-- Sufficiency for measurable data: finiteness. -/
lemma suff_fin_meas (hd : 1 ≤ d) {σ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hσ0 : 0 ≤ σ)
    (hσ : σ * p.toReal < 1) {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (hψ : Measurable ψ)
    (hg : ∀ i, Measurable (g i)) (hW : IsWeakGrad ψ g)
    (h1 : ∀ i, eLpNorm (g i) p volume ≠ ∞) (h2 : ∀ i, slobodeckij σ p (g i) ≠ ∞) (i : Fin d) :
    eLpNorm (phaseGrad ψ g i) p volume + slobodeckij σ p (phaseGrad ψ g i) < ∞ := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  set q := p.toReal with hq
  have hq0 : 0 < q := by linarith
  have hGm := measurable_opG hg
  have hFm := measurable_PG hψ hGm
  have hcd : (d : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hfe : phaseGrad ψ g i = fun x => PG ψ (opG g) x (EuclideanSpace.single i 1) :=
    funext fun x => phaseGrad_eq ψ g i x
  have hfm : Measurable (phaseGrad ψ g i) := by
    rw [hfe]
    exact (ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp hFm
  have hGp : ∫⁻ x, ‖opG g x‖ₑ ^ q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (lp_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← lp_rpow hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h1 j)
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
    rw [lp_rpow hp hpt hfm, hfe]
    refine ne_top_of_le_ne_top hGp ((lp_comp_le hp1 _ i).trans (lintegral_mono fun x => ?_))
    exact ENNReal.rpow_le_rpow (enorm_PG_le _ _ x) hq0.le
  · rcases hσ0.eq_or_lt with h0 | h0
    · simp [slobodeckij, ← h0]
    refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
    rw [slob_rpow h0 hp hpt hfm, hfe]
    refine ne_top_of_le_ne_top ?_ (tot_comp_le hp1 _ i)
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hfr : (Module.finrank ℝ (E d) : ℝ) = d := by simp
    rw [← hfr]
    refine core_fin volume hp1 (by positivity) hσ hψ hGm (hW.wg.rem volume hψ hGm) hGp ?_
    rw [hfr]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (tot_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← slob_rpow h0 hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h2 j)

/-- Sufficiency for measurable data: convergence. -/
lemma suff_conv_meas (hd : 1 ≤ d) {σ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hσ0 : 0 ≤ σ)
    (hσ : σ * p.toReal < 1) {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (hψ : Measurable ψ)
    (hg : ∀ i, Measurable (g i)) (hW : IsWeakGrad ψ g)
    {ψn : ℕ → E d → ℂ} {gn : ℕ → Fin d → E d → ℂ} (hψn : ∀ n, Measurable (ψn n))
    (hgn : ∀ n i, Measurable (gn n i)) (hWn : ∀ n, IsWeakGrad (ψn n) (gn n))
    (h1 : ∀ i, eLpNorm (g i) p volume ≠ ∞) (h2 : ∀ i, slobodeckij σ p (g i) ≠ ∞)
    (t0 : Tendsto (fun n => eLpNorm (ψn n - ψ) p volume) atTop (𝓝 0))
    (t1 : ∀ i, Tendsto (fun n => eLpNorm (gn n i - g i) p volume) atTop (𝓝 0))
    (t2 : ∀ i, Tendsto (fun n => slobodeckij σ p (gn n i - g i)) atTop (𝓝 0)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) p volume +
      slobodeckij σ p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i)) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  set q := p.toReal with hq
  have hq0 : 0 < q := by linarith
  have hGm := measurable_opG hg
  have hGnm := fun n => measurable_opG (hgn n)
  have hFm := measurable_PG hψ hGm
  have hFnm := fun n => measurable_PG (hψn n) (hGnm n)
  have hcd : (d : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hfe : ∀ n, phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i =
      fun x => (PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) (EuclideanSpace.single i 1) :=
    fun n => funext fun x => by
      rw [Pi.sub_apply, phaseGrad_eq, phaseGrad_eq, ContinuousLinearMap.sub_apply]
  have hfm : ∀ n, Measurable (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) := fun n => by
    rw [hfe]
    exact (ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp ((hFnm n).sub hFm)
  have hGp : ∫⁻ x, ‖opG g x‖ₑ ^ q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (lp_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← lp_rpow hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h1 j)
  have hdm : ∀ n j, Measurable ((gn n - g) j) := fun n j => (hgn n j).sub (hg j)
  have hsum : ∀ {f : ℕ → Fin d → ℝ≥0∞}, (∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) →
      Tendsto (fun n => (d : ℝ≥0∞) ^ (q - 1) * ∑ j, f n j) atTop (𝓝 0) := by
    intro f hf
    have h3 := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun j _ => hf j)
      (Or.inr hcd)
    simpa using h3
  have c0 : Tendsto (fun n => ∫⁻ x, ‖ψn n x - ψ x‖ₑ ^ q) atTop (𝓝 0) := by
    refine (tendsto_rpow hq0 t0).congr fun n => ?_
    rw [lp_rpow hp hpt ((hψn n).sub hψ)]; rfl
  have c1 : Tendsto (fun n => ∫⁻ x, ‖opG (gn n) x - opG g x‖ₑ ^ q) atTop (𝓝 0) := by
    refine tendsto_sq (hsum fun j => tendsto_rpow hq0 (t1 j)) fun n => ?_
    simp only [opG_sub]
    refine (lp_opG_le hp1 (hdm n)).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lp_rpow hp hpt ((hgn n j).sub (hg j))]; rfl
  have r0 := hW.wg.rem volume hψ hGm
  have rn := fun n => (hWn n).wg.rem volume (hψn n) (hGnm n)
  have c3 := core_lp volume hp1 hψn hGnm hψ hGm r0 hGp c0 c1
  have e1 : Tendsto (fun n => eLpNorm (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) p volume)
      atTop (𝓝 0) := by
    refine tendsto_of_rpow hq0 (tendsto_sq c3 fun n => ?_)
    rw [lp_rpow hp hpt (hfm n), hfe]
    exact lp_comp_le hp1 (fun x => PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) i
  have e2 : Tendsto (fun n => slobodeckij σ p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i))
      atTop (𝓝 0) := by
    rcases hσ0.eq_or_lt with h0 | h0
    · simp [slobodeckij, ← h0]
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hfr : (Module.finrank ℝ (E d) : ℝ) = d := by simp
    have hE : tot volume q (Module.finrank ℝ (E d) + σ * q) (opG g) ≠ ∞ := by
      rw [hfr]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (tot_opG_le hp1 hg)
      refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
      rw [← slob_rpow h0 hp hpt (hg j)]
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h2 j)
    have c2 : Tendsto (fun n => tot volume q (Module.finrank ℝ (E d) + σ * q)
        (fun x => opG (gn n) x - opG g x)) atTop (𝓝 0) := by
      rw [hfr]
      refine tendsto_sq (hsum fun j => tendsto_rpow hq0 (t2 j)) fun n => ?_
      simp only [opG_sub]
      refine (tot_opG_le hp1 (hdm n)).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [slob_rpow h0 hp hpt ((hgn n j).sub (hg j))]; rfl
    have c4 := core_conv volume hp1 (by positivity) hσ hψn hGnm hψ hGm rn r0 hGp hE c1 c2 c3
    rw [hfr] at c4
    refine tendsto_of_rpow hq0 (tendsto_sq c4 fun n => ?_)
    rw [slob_rpow h0 hp hpt (hfm n), hfe]
    exact tot_comp_le hp1 (fun x => PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) i
  simpa using e1.add e2

lemma phaseGrad_congr {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ} (h1 : ψ =ᵐ[volume] ψ')
    (h2 : ∀ i, g i =ᵐ[volume] g' i) (i : Fin d) :
    phaseGrad ψ g i =ᵐ[volume] phaseGrad ψ' g' i := by
  filter_upwards [h1, h2 i] with x h3 h4
  simp only [phaseGrad, h3, h4]

theorem sufficiency (hd : 1 ≤ d) {s : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hsp : s < 1 + 1 / p.toReal) : PhaseGradContinuous d s p := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hq0 : 0 < p.toReal := by linarith
  have hs2 : s < 2 := by
    have : 1 / p.toReal ≤ 1 := by rw [div_le_one hq0]; exact hp1
    linarith
  have hfl : ⌊s⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; constructor <;> norm_num <;> linarith
  have hfl2 : ⌊s - 1⌋₊ = 0 := by rw [Nat.floor_eq_zero]; linarith
  have hfr2 : Int.fract (s - 1) = Int.fract s := by simp
  have hfrs : Int.fract s = s - 1 := by
    rw [← hfr2, Int.fract_eq_self]; constructor <;> linarith
  set σ := Int.fract s with hσd
  have hσ0 : 0 ≤ σ := Int.fract_nonneg s
  have hσ : σ * p.toReal < 1 := by
    rw [hfrs]
    have : s - 1 < 1 / p.toReal := by linarith
    rwa [lt_div_iff₀ hq0] at this
  have hN1 : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g → sobolevNorm s p ψ =
      eLpNorm ψ p volume + ∑ i, (eLpNorm (g i) p volume + slobodeckij σ p (g i)) := by
    intro ψ g h
    rw [sobolevNorm, hfl]; exact aux_one h
  have hN0 : ∀ f : E d → ℂ, sobolevNorm (s - 1) p f =
      eLpNorm f p volume + slobodeckij σ p f := by
    intro f
    rw [sobolevNorm, hfl2, hfr2]; rfl
  -- finiteness of the pieces
  have hfin : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g → sobolevNorm s p ψ < ∞ →
      (∀ i, eLpNorm (g i) p volume ≠ ∞) ∧ ∀ i, slobodeckij σ p (g i) ≠ ∞ := by
    intro ψ g h h'
    rw [hN1 h] at h'
    have h3 := fun i => ENNReal.sum_lt_top.1 (ENNReal.add_lt_top.1 h').2 i (Finset.mem_univ i)
    exact ⟨fun i => (ENNReal.add_lt_top.1 (h3 i)).1.ne, fun i => (ENNReal.add_lt_top.1 (h3 i)).2.ne⟩
  -- measurable representatives
  have hrep : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g →
      ∃ (ψ' : E d → ℂ) (g' : Fin d → E d → ℂ), Measurable ψ' ∧ (∀ i, Measurable (g' i)) ∧
        ψ =ᵐ[volume] ψ' ∧ ∀ i, g i =ᵐ[volume] g' i := by
    intro ψ g h
    exact ⟨h.1.aestronglyMeasurable.mk ψ, fun i => (h.2 i).1.aestronglyMeasurable.mk (g i),
      h.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      fun i => (h.2 i).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      h.1.aestronglyMeasurable.ae_eq_mk, fun i => (h.2 i).1.aestronglyMeasurable.ae_eq_mk⟩
  constructor
  · intro ψ g hW hψ i
    obtain ⟨h1, h2⟩ := hfin hW hψ
    obtain ⟨ψ', g', m1, m2, a1, a2⟩ := hrep hW
    rw [hN0, eLpNorm_congr_ae (phaseGrad_congr a1 a2 i), slob_congr (phaseGrad_congr a1 a2 i)]
    refine suff_fin_meas hd hp hpt hσ0 hσ m1 m2 (hW.congr a1 a2) (fun j => ?_) (fun j => ?_) i
    · rw [← eLpNorm_congr_ae (a2 j)]; exact h1 j
    · rw [← slob_congr (a2 j)]; exact h2 j
  · intro ψ g ψn gn hW hWn hψ _ hlim i
    obtain ⟨h1, h2⟩ := hfin hW hψ
    obtain ⟨ψ', g', m1, m2, a1, a2⟩ := hrep hW
    choose ψn' gn' mn1 mn2 an1 an2 using fun n => hrep (hWn n)
    simp only [hN0]
    have hcg : ∀ n, phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i =ᵐ[volume]
        phaseGrad (ψn' n) (gn' n) i - phaseGrad ψ' g' i := fun n =>
      (phaseGrad_congr (an1 n) (an2 n) i).sub (phaseGrad_congr a1 a2 i)
    simp only [eLpNorm_congr_ae (hcg _), slob_congr (hcg _)]
    have hdiff := fun n => hN1 ((hWn n).sub hW)
    have hb1 : ∀ n j, eLpNorm (gn n j - g j) p volume + slobodeckij σ p (gn n j - g j) ≤
        sobolevNorm s p (ψn n - ψ) := by
      intro n j
      rw [hdiff n]
      refine le_trans ?_ le_add_self
      exact Finset.single_le_sum (f := fun j => eLpNorm ((gn n - g) j) p volume +
        slobodeckij σ p ((gn n - g) j)) (fun _ _ => zero_le) (Finset.mem_univ j)
    refine suff_conv_meas hd hp hpt hσ0 hσ m1 m2 (hW.congr a1 a2) mn1 mn2
      (fun n => (hWn n).congr (an1 n) (an2 n)) (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
      (fun j => ?_) i
    · rw [← eLpNorm_congr_ae (a2 j)]; exact h1 j
    · rw [← slob_congr (a2 j)]; exact h2 j
    · refine tendsto_sq hlim fun n => ?_
      rw [← eLpNorm_congr_ae ((an1 n).sub a1), hdiff n]
      exact le_self_add
    · refine tendsto_sq hlim fun n => ?_
      rw [← eLpNorm_congr_ae ((an2 n j).sub (a2 j))]
      exact le_self_add.trans (hb1 n j)
    · refine tendsto_sq hlim fun n => ?_
      rw [← slob_congr ((an2 n j).sub (a2 j))]
      exact le_add_self.trans (hb1 n j)

end suff

section smooth
variable {d : ℕ}

lemma isWeakGrad_smooth {f : E d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsWeakGrad f (fun i x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine ⟨hf.continuous.locallyIntegrable, fun i => ⟨?_, fun φ hφ hc => ?_⟩⟩
  · exact (by fun_prop : Continuous fun x => fderiv ℝ f x _).locallyIntegrable
  · set v : E d := EuclideanSpace.single i 1
    have hfv : Continuous fun x => fderiv ℝ f x v := by fun_prop
    have hd : ∀ x, fderiv ℝ (fun x => ((φ x : ℝ) : ℂ)) x v = ((fderiv ℝ φ x v : ℝ) : ℂ) := by
      intro x
      have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := (Complex.ofRealCLM.hasFDerivAt (x := φ x)).comp x h1
      rw [show (fun x => ((φ x : ℝ) : ℂ)) = Complex.ofRealCLM ∘ φ from rfl, h2.fderiv]
      simp
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
      (f := fun x => ((φ x : ℝ) : ℂ)) (g := f) (v := v)
      (by simp only [hd]
          exact test_integrable hf.continuous.locallyIntegrable (dtest_cont hφ v) (dtest_supp hc v))
      (test_integrable hfv.locallyIntegrable hφ.continuous hc)
      (test_integrable hf.continuous.locallyIntegrable hφ.continuous hc)
      (fun x _ => (Complex.ofRealCLM.differentiableAt).comp x (hφ.differentiable (by simp) x))
      (fun x _ => hf.differentiable (by simp) x)
    simp only [hd] at h
    rw [h, neg_neg]

lemma slob_finite {f : E d → ℂ} (hd : 1 ≤ d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) : slobodeckij σ p f < ∞ := by
  rcases h0.eq_or_lt with h0 | h0
  · simp [slobodeckij, ← h0]
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hLn : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x y => hL.norm_sub_le x y
  by_cases hpt : p = ∞
  · subst hpt
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [slobodeckij, if_neg h0.ne']
    have hm : Measurable fun z : E d × E d =>
      ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / (∞ : ℝ≥0∞).toReal + σ) := by
      have := hf.continuous.measurable
      fun_prop
    refine (eLpNorm_le_of_ae_bound (C := L + 2 * M) hm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)).trans_lt (by simp)
    simp only [ENNReal.toReal_top, div_zero, zero_add]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    by_cases hz : ‖z.1 - z.2‖ ≤ 1
    · by_cases hz0 : ‖z.1 - z.2‖ = 0
      · have := hLn z.1 z.2
        rw [hz0] at this ⊢
        rw [mul_zero] at this
        exact this.trans (by positivity)
      · have hpos : 0 < ‖z.1 - z.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
        have : ‖z.1 - z.2‖ ≤ ‖z.1 - z.2‖ ^ σ := by
          conv_lhs => rw [← Real.rpow_one ‖z.1 - z.2‖]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hz h1.le
        calc _ ≤ L * ‖z.1 - z.2‖ := hLn _ _
          _ ≤ (L + 2 * M) * ‖z.1 - z.2‖ ^ σ := by gcongr; linarith
    · push Not at hz
      have h2 : 1 ≤ ‖z.1 - z.2‖ ^ σ := Real.one_le_rpow hz.le h0.le
      calc _ ≤ ‖f z.1‖ + ‖f z.2‖ := norm_sub_le _ _
        _ ≤ (L + 2 * M) * 1 := by linarith [hM z.1, hM z.2, L.coe_nonneg]
        _ ≤ _ := by gcongr
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hfm := hf.continuous.measurable
  have hq0 : 0 < p.toReal := by linarith
  refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
  rw [slob_rpow h0 hp hpt hfm]
  set q := p.toReal with hq
  set b : ℝ := d + σ * q with hb
  have hb0 : 0 < b := by positivity
  have hfr : Module.finrank ℝ (E d) = d := by simp
  refine ne_top_of_le_ne_top ?_ (tot_le volume (r := rr 0) hp1 hfm)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  swap
  · refine ENNReal.mul_ne_top (far_const volume (by rw [hfr, hb]; linarith [mul_pos h0 hq0])
      (rr_pos 0)) ?_
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top q) (by simp)) ?_
    rw [← lp_rpow hp hpt hfm]
    exact ENNReal.rpow_ne_top_of_nonneg hq0.le (hf.continuous.memLp_of_hasCompactSupport hc).ne
  -- the near part
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E d)
  have hf0 : ∀ x, x ∉ ball (0 : E d) R → f x = 0 := fun x hx => by
    by_contra h; exact hx (hR (subset_tsupport f h))
  set c : ℝ≥0∞ := (L : ℝ≥0∞) ^ q * volume (ball (0 : E d) (R + 1)) with hcdef
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp))
    measure_ball_lt_top.ne
  have hmod : ∀ h ∈ ball (0 : E d) 1, modN volume q f h ≤ ‖h‖ₑ ^ q * c := by
    intro h hh
    rw [mem_ball_zero_iff] at hh
    calc _ ≤ ∫⁻ x, (ball (0 : E d) (R + 1)).indicator (fun _ => ((L : ℝ≥0∞) * ‖h‖ₑ) ^ q) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : E d) (R + 1)
          · rw [Set.indicator_of_mem hx]
            gcongr
            have := hLn (x + h) x
            rw [add_sub_cancel_left] at this
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal this
          · rw [mem_ball_zero_iff, not_lt] at hx
            have h3 : x ∉ ball (0 : E d) R := by rw [mem_ball_zero_iff]; linarith
            have h4 : x + h ∉ ball (0 : E d) R := by
              rw [mem_ball_zero_iff]
              have := norm_sub_le (x + h) h
              rw [add_sub_cancel_right] at this
              linarith
            rw [hf0 _ h3, hf0 _ h4]; simp [hq0]
      _ = _ := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            ENNReal.mul_rpow_of_nonneg _ _ hq0.le]; ring
  set β := volume (ball (0 : E d) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  have hr01 : ∀ j, ball (0 : E d) (rr j) ⊆ ball 0 1 := fun j => by
    have := ball_subset_ball (x := (0 : E d)) (rr_anti (Nat.zero_le j))
    simpa [rr] using this
  refine ne_top_of_le_ne_top ?_ (ball_le_sum volume hb0 0 (measurable_modN volume hfm))
  refine ENNReal.mul_ne_top (two_rpow_ne_top b) ?_
  set D : ℝ≥0∞ := 2 ^ (σ * q - q) with hD
  have hD1 : D < 1 := by
    rw [hD, show σ * q - q = -(q - σ * q) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by nlinarith))
  have hterm : ∀ j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (0 + j) *
      ∫⁻ h in ball 0 (rr (0 + j)), modN volume q f h ≤ D ^ j * (c * β) := by
    intro j
    rw [zero_add]
    calc _ ≤ ((2 : ℝ≥0∞) ^ b) ^ j * ∫⁻ h in ball (0 : E d) (rr j), ENNReal.ofReal (rr j) ^ q * c := by
          refine mul_le_mul_right ?_ _
          refine setLIntegral_mono' measurableSet_ball fun h hh => (hmod h (hr01 j hh)).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hh).le
      _ = (((2 : ℝ≥0∞) ^ b) ^ j * ((2 : ℝ≥0∞) ^ (-q)) ^ j * (2⁻¹ ^ d) ^ j) * (c * β) := by
          rw [setLIntegral_const, ball_rr, hfr]
          have : ENNReal.ofReal (rr j) ^ q = ((2 : ℝ≥0∞) ^ (-q)) ^ j := by
            rw [← ofReal_rr_rpow, neg_neg]
          rw [this]; ring
      _ = _ := by
          rw [← mul_pow, ← mul_pow]
          congr 2
          have : (2⁻¹ : ℝ≥0∞) ^ d = 2 ^ (-(d : ℝ)) := by
            rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
          rw [this, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
            ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), hD, hb]
          congr 1; ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hD1).ne')
    (ENNReal.mul_ne_top hct hβt)

lemma aux_finite (hd : 1 ≤ d) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    ∀ {f : E d → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → sobolevNormAux σ p m f < ∞ := by
  induction m with
  | zero =>
    intro f hf hc
    exact ENNReal.add_lt_top.2 ⟨(hf.continuous.memLp_of_hasCompactSupport hc),
      slob_finite hd hf hc h0 h1 hp⟩
  | succ m ih =>
    intro f hf hc
    refine ENNReal.add_lt_top.2 ⟨(hf.continuous.memLp_of_hasCompactSupport hc), ?_⟩
    refine lt_of_le_of_lt (iInf₂_le _ (isWeakGrad_smooth hf)) ?_
    refine ENNReal.sum_lt_top.2 fun i _ => ih ?_ ?_
    · exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    · exact hc.fderiv_apply ℝ _

lemma IsWeakGrad.smul {f : E d → ℂ} {g : Fin d → E d → ℂ} (h : IsWeakGrad f g) (c : ℂ) :
    IsWeakGrad (c • f) (fun i => c • g i) := by
  refine ⟨h.1.smul c, fun i => ⟨(h.2 i).1.smul c, fun φ hφ hc => ?_⟩⟩
  have e := (h.2 i).2 φ hφ hc
  have e1 : ∀ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * (c • f) x =
      c * (((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * f x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ∀ x, ((φ x : ℝ) : ℂ) * (c • g i) x = c * (((φ x : ℝ) : ℂ) * g i x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, e]; ring

lemma aux_smul {σ : ℝ} {p : ℝ≥0∞} {c : ℂ} (hc : c ≠ 0) (m : ℕ) :
    ∀ f : E d → ℂ, sobolevNormAux σ p m (c • f) ≤ ‖c‖ₑ * sobolevNormAux σ p m f := by
  have hc0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  induction m with
  | zero =>
    intro f
    simp only [sobolevNormAux]
    rw [mul_add]
    refine add_le_add eLpNorm_const_smul_le ?_
    unfold slobodeckij
    split_ifs
    · simp
    have : (fun z : E d × E d => ‖(c • f) z.1 - (c • f) z.2‖ /
        ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ)) =
        ‖c‖ • fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ) := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_div_assoc]
    rw [this]
    refine eLpNorm_const_smul_le.trans (le_of_eq ?_)
    rw [← ofReal_norm, norm_norm, ofReal_norm]
  | succ m ih =>
    intro f
    simp only [sobolevNormAux]
    rw [mul_add]
    refine add_le_add eLpNorm_const_smul_le ?_
    rw [ENNReal.mul_iInf_of_ne hc0 enorm_ne_top]
    refine le_iInf fun g => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 enorm_ne_top]
    refine le_iInf fun hg => ?_
    refine (iInf₂_le _ (hg.smul c)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ih (g i)

lemma aux_ge {σ : ℝ} {p : ℝ≥0∞} (m : ℕ) (f : E d → ℂ) :
    eLpNorm f p volume ≤ sobolevNormAux σ p m f := by
  cases m <;> exact le_self_add

end smooth

section necessity
variable {d : ℕ}

/-- Coordinate of a sum/translate. -/
lemma single_coord (i : Fin d) (t : ℝ) : (t • (EuclideanSpace.single i (1 : ℝ) : E d)) i = t := by
  simp

lemma single_norm (i : Fin d) (t : ℝ) : ‖t • (EuclideanSpace.single i (1 : ℝ) : E d)‖ = |t| := by
  rw [norm_smul]; simp

/-- Lower bound for the modulus of continuity of a function equal to the sign near `0`. -/
lemma modN_lower {q : ℝ} (hq : 1 ≤ q) (i : Fin d) {F : E d → ℂ} (hF : Measurable F)
    (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) (h : E d) (hh : ‖h‖ < 1 / 2)
    (hi : 0 < h i) :
    ENNReal.ofReal (h i) * volume {x : E d | ‖x‖ < 1 / 4 ∧ x i ≤ 0} ≤ modN volume q F h := by
  set t := h i with ht
  have hth : t ≤ ‖h‖ := (le_abs_self _).trans (PiLp.norm_apply_le h i)
  set e : E d := EuclideanSpace.single i 1 with he
  set A : Set (E d) := {x | ‖x‖ < 1 / 2 ∧ -t < x i ∧ x i ≤ 0} with hA
  set H : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i ≤ 0} with hH
  have hci : Measurable fun x : E d => x i := by fun_prop
  have hAm : MeasurableSet A := by
    have : A = {x : E d | ‖x‖ < 1 / 2} ∩ ({x : E d | -t < x i} ∩ {x : E d | x i ≤ 0}) := rfl
    rw [this]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) hci).inter (measurableSet_le hci (by fun_prop)))
  set M := ⌈1 / (4 * t)⌉₊ with hM
  have hcov : H ⊆ ⋃ k ∈ Finset.range M, (fun x => x + ((k : ℝ) * t) • e) ⁻¹' A := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hy : -x i < 1 / 4 := by
      have := (neg_le_abs (x i)).trans (PiLp.norm_apply_le x i)
      linarith
    have hy0 : 0 ≤ -x i := by linarith
    set k := ⌊-x i / t⌋₊ with hk
    have hk1 : (k : ℝ) ≤ -x i / t := Nat.floor_le (by positivity)
    have hk2 : -x i / t < k + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hi] at hk1
    rw [div_lt_iff₀ hi] at hk2
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, ?_, ?_⟩
    · have h1 : (k : ℝ) < 1 / (4 * t) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      exact_mod_cast h1.trans_le (Nat.le_ceil _)
    · have hc : (x + ((k : ℝ) * t) • e) i = x i + k * t := by
        rw [PiLp.add_apply, he, single_coord]
      refine ⟨?_, ?_, ?_⟩
      · refine (norm_add_le _ _).trans_lt ?_
        rw [he, single_norm, abs_of_nonneg (by positivity)]
        linarith
      · rw [hc]; linarith
      · rw [hc]; linarith
  have hHA : volume H ≤ M * volume A := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_add_right]
    simp
  have hMt : t * M ≤ 1 := by
    have h1 : (M : ℝ) < 1 / (4 * t) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t * (1 / (4 * t) + 1) = 1 / 4 + t := by field_simp
    nlinarith
  calc _ ≤ ENNReal.ofReal t * (M * volume A) := by gcongr
    _ = ENNReal.ofReal (t * M) * volume A := by
        rw [ENNReal.ofReal_mul hi.le, ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ 1 * volume A := by gcongr; exact ENNReal.ofReal_le_one.2 hMt
    _ = ∫⁻ x, A.indicator 1 x := by rw [one_mul, lintegral_indicator_one hAm]
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A
        swap
        · rw [Set.indicator_of_notMem hx]; exact zero_le
        rw [Set.indicator_of_mem hx]
        obtain ⟨hx1, hx2, hx3⟩ := hx
        have b1 : x ∈ ball (0 : E d) 1 := by rw [mem_ball_zero_iff]; linarith
        have b2 : x + h ∈ ball (0 : E d) 1 := by
          rw [mem_ball_zero_iff]; linarith [norm_add_le x h]
        have b3 : 0 < (x + h) i := by rw [PiLp.add_apply]; linarith
        have b4 : Real.sign (x i) ≤ 0 := by
          rcases hx3.eq_or_lt with h0 | h0
          · rw [h0, Real.sign_zero]
          · rw [Real.sign_of_neg h0]; norm_num
        simp only [Pi.one_apply]
        refine ENNReal.one_le_rpow ?_ (by linarith)
        rw [hs _ b1, hs _ b2, Real.sign_of_pos b3, ← Complex.ofReal_sub, ← ofReal_norm,
          Complex.norm_real, ENNReal.one_le_ofReal, Real.norm_eq_abs]
        exact le_trans (by linarith) (le_abs_self _)

/-- The Slobodeckij energy of a function equal to the sign near `0` is infinite. -/
lemma tot_sign {q b : ℝ} (hq : 1 ≤ q) (hb : (d : ℝ) + 1 ≤ b) (i : Fin d) {F : E d → ℂ}
    (hF : Measurable F) (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) :
    tot volume q b F = ∞ := by
  have hb0 : 0 < b := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  haveI : Nonempty (Fin d) := ⟨i⟩
  have hfr : Module.finrank ℝ (E d) = d := by simp
  by_contra hne
  set H : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i ≤ 0} with hH
  have hH0 : volume H ≠ 0 := by
    have ho : IsOpen {x : E d | ‖x‖ < 1 / 4 ∧ x i < 0} :=
      IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    have hne : ({x : E d | ‖x‖ < 1 / 4 ∧ x i < 0}).Nonempty := by
      refine ⟨(-(1 / 8) : ℝ) • EuclideanSpace.single i 1, ?_, ?_⟩
      · rw [single_norm]; norm_num
      · rw [single_coord]; norm_num
    refine fun h0 => (ho.measure_pos volume hne).ne' (measure_mono_null ?_ h0)
    exact fun x hx => ⟨hx.1, hx.2.le⟩
  set β := volume (ball (0 : E d) 1) with hβ
  have hβ0 : β ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  set c : ℝ≥0∞ := (4⁻¹ * volume H) * (4⁻¹ ^ d * β) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by simp) hH0) (mul_ne_zero (pow_ne_zero _ (by simp)) hβ0)
  have hlow : ∀ j : ℕ, c ≤ ((2 : ℝ≥0∞) ^ b) ^ (1 + j) *
      ∫⁻ h in ball 0 (rr (1 + j)), modN volume q F h := by
    intro j
    set k := 1 + j with hk
    have hrk : rr k ≤ 1 / 2 := by
      have := rr_anti (show 1 ≤ k by omega)
      simpa [rr] using this
    have hr0 := rr_pos k
    set z : E d := (rr k / 2) • EuclideanSpace.single i 1 with hz
    have hsub : ball z (rr k / 4) ⊆ ball 0 (rr k) := by
      intro h hh
      rw [mem_ball_iff_norm] at hh
      rw [mem_ball_zero_iff]
      have h1 : ‖z‖ = rr k / 2 := by rw [hz, single_norm, abs_of_pos (by positivity)]
      have h2 := norm_add_le (h - z) z
      rw [sub_add_cancel] at h2
      linarith
    have h4 : ENNReal.ofReal (rr k / 4) = 4⁻¹ * ENNReal.ofReal (rr k) := by
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have h3 : ∫⁻ h in ball 0 (rr k), modN volume q F h ≥
        ENNReal.ofReal (rr k / 4) * volume H * volume (ball z (rr k / 4)) := by
      calc ENNReal.ofReal (rr k / 4) * volume H * volume (ball z (rr k / 4)) =
            ∫⁻ _ in ball z (rr k / 4), ENNReal.ofReal (rr k / 4) * volume H := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ h in ball z (rr k / 4), modN volume q F h := by
            refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
            have h5 : ‖h‖ < rr k := mem_ball_zero_iff.1 (hsub hh)
            have h6 : rr k / 4 ≤ h i := by
              rw [mem_ball_iff_norm] at hh
              have h7 := (neg_le_abs ((h - z) i)).trans (PiLp.norm_apply_le (h - z) i)
              have h8 : (h - z) i = h i - rr k / 2 := by
                rw [PiLp.sub_apply, hz, single_coord]
              rw [h8] at h7
              linarith
            refine le_trans ?_ (modN_lower hq i hF hs h (by linarith) (by linarith))
            gcongr
        _ ≤ _ := lintegral_mono_set hsub
    refine le_trans ?_ (mul_le_mul_right h3 _)
    rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < rr k / 4), hfr,
      ENNReal.ofReal_pow (by positivity), h4]
    have hone : (1 : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ b) ^ k * ENNReal.ofReal (rr k) ^ (d + 1) := by
      have e1 : (2 : ℝ≥0∞) ^ (d + 1) * 2⁻¹ ^ (d + 1) = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      calc (1 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (d + 1)) ^ k * (2⁻¹ ^ k) ^ (d + 1) := by
            rw [← pow_mul 2⁻¹, mul_comm k, pow_mul 2⁻¹, ← mul_pow, e1, one_pow]
        _ ≤ _ := by
            rw [ofReal_rr]
            gcongr
            rw [← ENNReal.rpow_natCast]
            refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; exact hb
    calc c = 1 * c := (one_mul _).symm
      _ ≤ (((2 : ℝ≥0∞) ^ b) ^ k * ENNReal.ofReal (rr k) ^ (d + 1)) * c := by gcongr
      _ = _ := by rw [hc]; ring
  have h1 := sum_ball volume hb0 1 (measurable_modN (p := q) volume hF)
  have h2 : geo (2 ^ b) * ∫⁻ h in ball (0 : E d) (rr 1), ‖h‖ₑ ^ (-b) * modN volume q F h ≠ ∞ :=
    ENNReal.mul_ne_top (geo_ne_top (one_lt_two_rpow hb0))
      (ne_top_of_le_ne_top hne (energy_le_tot volume q b (rr 1) F))
  refine h2 (top_le_iff.1 (le_trans ?_ h1))
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc0]
  exact ENNReal.tsum_le_tsum hlow

/-- A function equal to the sign near `0` has no weak gradient. -/
lemma no_weakGrad_sign (i : Fin d) {F : E d → ℂ} {g : Fin d → E d → ℂ} (hF : Measurable F)
    (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) : ¬ IsWeakGrad F g := by
  intro hW0
  set e : E d := EuclideanSpace.single i 1 with he
  -- measurable representative of the gradient
  set g' : Fin d → E d → ℂ := fun j => (hW0.2 j).1.aestronglyMeasurable.mk (g j) with hg'
  have hgm : ∀ j, Measurable (g' j) := fun j =>
    (hW0.2 j).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hW : IsWeakGrad F g' := hW0.congr (ae_eq_refl _) fun j =>
    (hW0.2 j).1.aestronglyMeasurable.ae_eq_mk
  have hd0 : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x e : ℝ) : ℂ) = 0 := by
    intro φ hφ hc
    have h1 := (isWeakGrad_smooth (d := d) (f := fun _ => (1 : ℂ)) contDiff_const).2 i |>.2 φ hφ hc
    simpa using h1
  -- the derivative vanishes on both sides
  have hside : ∀ (U : Set (E d)) (c : ℂ), IsOpen U → (∀ x ∈ U, F x = c) →
      ∀ᵐ x, x ∈ U → g' i x = 0 := by
    intro U c hU hc
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hW.2 i).1.locallyIntegrableOn _) ?_
    intro φ hφ hφc hφU
    have h1 := (hW.2 i).2 φ hφ hφc
    simp only [Complex.real_smul]
    have h2 : ∀ x, ((fderiv ℝ φ x e : ℝ) : ℂ) * F x = c * ((fderiv ℝ φ x e : ℝ) : ℂ) := by
      intro x
      by_cases hx : x ∈ U
      · rw [hc x hx, mul_comm]
      · have : fderiv ℝ φ x = 0 := by
          by_contra hne
          exact hx (hφU (support_fderiv_subset ℝ hne))
        simp [this]
    simp only [← he, h2] at h1
    rw [integral_const_mul, hd0 φ hφ hφc, mul_zero] at h1
    exact neg_eq_zero.1 h1.symm
  have hcc : Continuous fun x : E d => x i := by fun_prop
  have h1 := hside {x | ‖x‖ < 1 ∧ 0 < x i} 1
    (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    fun x hx => by rw [hs x (mem_ball_zero_iff.2 hx.1), Real.sign_of_pos hx.2]; simp
  have h2 := hside {x | ‖x‖ < 1 ∧ x i < 0} (-1)
    (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    fun x hx => by rw [hs x (mem_ball_zero_iff.2 hx.1), Real.sign_of_neg hx.2]; simp
  have h3 : ∀ᵐ x : E d, x i ≠ 0 := by
    have h4 := Measure.addHaar_submodule (volume : Measure (E d))
      (LinearMap.ker ((EuclideanSpace.proj i : E d →L[ℝ] ℝ) : E d →ₗ[ℝ] ℝ)) (by
        intro htop
        have : e ∈ LinearMap.ker ((EuclideanSpace.proj i : E d →L[ℝ] ℝ) : E d →ₗ[ℝ] ℝ) := by
          rw [htop]; trivial
        simp [he] at this)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h4
    simpa using hx
  have hg0 : ∀ᵐ x : E d, x ∈ ball (0 : E d) 1 → g' i x = 0 := by
    filter_upwards [h1, h2, h3] with x a1 a2 a3 hx
    rw [mem_ball_zero_iff] at hx
    rcases lt_or_gt_of_ne a3 with h0 | h0
    · exact a2 ⟨hx, h0⟩
    · exact a1 ⟨hx, h0⟩
  -- the fundamental theorem of calculus gives a contradiction
  set h : E d := (1 / 2 : ℝ) • e with hh
  have hhn : ‖h‖ = 1 / 2 := by rw [hh, single_norm]; norm_num
  have hGm := measurable_opG hgm
  have hap : ∀ y, opG g' y h = ((1 / 2 : ℝ) : ℂ) * g' i y := by
    intro y; rw [hh, map_smul, opG_single, Complex.real_smul]
  set B : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i < 0} with hB
  have hB1 : IsOpen B :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  have hm : Measurable fun z : E d × ℝ => ‖g' i (z.1 + z.2 • h)‖ₑ := by
    have := hgm i
    fun_prop
  have hz : ∫⁻ x in B, (∫⁻ s in Icc (0 : ℝ) 1, ‖g' i (x + s • h)‖ₑ) = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc]
    · simp
    intro s hs1
    dsimp only
    rw [setLIntegral_eq_zero_iff hB1.measurableSet (by have := hgm i; fun_prop)]
    have h5 := (measurePreserving_add_right (volume : Measure (E d)) (s • h)).quasiMeasurePreserving.ae hg0
    filter_upwards [h5] with x hx hxB
    have : x + s • h ∈ ball (0 : E d) 1 := by
      rw [mem_ball_zero_iff]
      have h6 : ‖s • h‖ ≤ 1 / 2 := by
        rw [norm_smul, hhn, Real.norm_eq_abs, abs_of_nonneg hs1.1]
        linarith [hs1.2]
      linarith [norm_add_le x (s • h), hxB.1]
    rw [hx this]; simp
  have hz2 : ∀ᵐ x, x ∈ B → (∫⁻ s in Icc (0 : ℝ) 1, ‖g' i (x + s • h)‖ₑ) = 0 := by
    rwa [setLIntegral_eq_zero_iff hB1.measurableSet hm.lintegral_prod_right'] at hz
  have hcontra : ∀ᵐ x, x ∉ {x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0} := by
    filter_upwards [hz2, ftc volume hF hGm hW.wg h] with x hx1 hx2 hxB
    obtain ⟨b1, b2, b3⟩ := hxB
    have c1 : F x = -1 := by
      rw [hs x (by rw [mem_ball_zero_iff]; linarith), Real.sign_of_neg b3]; simp
    have c2 : F (x + h) = 1 := by
      have h7 : (x + h) i = x i + 1 / 2 := by rw [PiLp.add_apply, hh, single_coord]
      rw [hs _ (by rw [mem_ball_zero_iff]; linarith [norm_add_le x h]), h7,
        Real.sign_of_pos (by linarith)]; simp
    have c3 : ∫ s in Icc (0 : ℝ) 1, opG g' (x + s • h) h = 0 := by
      simp only [hap]
      rw [integral_const_mul]
      have h8 : ‖∫ s in Icc (0 : ℝ) 1, g' i (x + s • h)‖ₑ ≤ 0 :=
        (enorm_integral_le_lintegral_enorm _).trans (hx1 ⟨b1, b3⟩).le
      rw [enorm_eq_zero.1 (le_antisymm h8 zero_le), mul_zero]
    rw [c1, c2, c3] at hx2
    norm_num at hx2
  have ho : IsOpen {x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0} :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
      (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
  have hne : ({x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0}).Nonempty := by
    refine ⟨(-(1 / 8) : ℝ) • EuclideanSpace.single i 1, ?_, ?_, ?_⟩
    · rw [single_norm]; norm_num
    · rw [single_coord]; norm_num
    · rw [single_coord]; norm_num
  refine (ho.measure_pos volume hne).ne' ?_
  simpa [ae_iff] using hcontra

/-- The cutoff. -/
noncomputable def cut : ContDiffBump (0 : E d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The test function `χ(x) (x_i + c)`. -/
noncomputable def tst (i : Fin d) (c : ℝ) : E d → ℂ :=
  fun x => (((cut (d := d)) x * (x i + c) : ℝ) : ℂ)

lemma cut_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => (((cut (d := d)) x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (cut (d := d)).contDiff

lemma cut_supp : HasCompactSupport (fun x : E d => (((cut (d := d)) x : ℝ) : ℂ)) :=
  (cut (d := d)).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

lemma tst_smooth (i : Fin d) (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tst i c) := by
  refine Complex.ofRealCLM.contDiff.comp ((cut (d := d)).contDiff.mul ?_)
  exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff).add contDiff_const

lemma tst_supp (i : Fin d) (c : ℝ) : HasCompactSupport (tst (d := d) i c) := by
  have h := (cut (d := d)).hasCompactSupport.mul_right (f' := fun x : E d => x i + c)
  exact h.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

/-- The gradient of the test function. -/
noncomputable def tstG (i : Fin d) (c : ℝ) : Fin d → E d → ℂ :=
  fun j x => fderiv ℝ (tst i c) x (EuclideanSpace.single j 1)

lemma phase_tst (i : Fin d) (c : ℝ) (x : E d) (hx : x ∈ ball (0 : E d) 1) :
    phaseGrad (tst i c) (tstG i c) i x = ((Real.sign (x i + c) : ℝ) : ℂ) := by
  have h1 : tst (d := d) i c =ᶠ[𝓝 x] fun x => ((x i + c : ℝ) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have : (cut (d := d)) y = 1 := (cut (d := d)).one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [tst, this, one_mul]
  have h2 : tstG (d := d) i c i x = 1 := by
    have h3 : HasFDerivAt (fun x : E d => x i + c) (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x :=
      ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt).add_const c
    have h4 := (Complex.ofRealCLM.hasFDerivAt (x := x i + c)).comp x h3
    simp only [tstG]
    rw [h1.fderiv_eq, show (fun x : E d => ((x i + c : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fun x : E d => x i + c from rfl, h4.fderiv]
    simp
  have h3 : tst (d := d) i c x = ((x i + c : ℝ) : ℂ) := h1.eq_of_nhds
  unfold phaseGrad
  rw [h2, h3]
  set t := x i + c
  rcases lt_trichotomy t 0 with h | h | h
  · rw [if_neg (by exact_mod_cast h.ne), Real.sign_of_neg h, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne
    push_cast; field_simp
  · rw [if_pos (by exact_mod_cast h), h, Real.sign_zero]; simp
  · rw [if_neg (by exact_mod_cast h.ne'), Real.sign_of_pos h, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast; field_simp

lemma phase_meas (i : Fin d) (c : ℝ) : Measurable (phaseGrad (tst (d := d) i c) (tstG i c) i) := by
  have h1 : Measurable (tst (d := d) i c) := (tst_smooth i c).continuous.measurable
  have h2 : ∀ j, Measurable (tstG (d := d) i c j) := fun j => by
    have : Continuous (fderiv ℝ (tst (d := d) i c)) := (tst_smooth i c).continuous_fderiv (by simp)
    exact (by unfold tstG; fun_prop : Continuous (tstG (d := d) i c j)).measurable
  have h3 : phaseGrad (tst (d := d) i c) (tstG i c) i = fun x =>
      PG (tst i c) (opG (tstG i c)) x (EuclideanSpace.single i 1) :=
    funext fun x => phaseGrad_eq _ _ i x
  rw [h3]
  exact (ContinuousLinearMap.apply ℝ ℂ
    (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp
    (measurable_PG h1 (measurable_opG h2))

theorem necessity (hd : 1 ≤ d) {s : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hC : PhaseGradContinuous d s p) : p ≠ ∞ ∧ s < 1 + 1 / p.toReal := by
  obtain ⟨hC1, hC2⟩ := hC
  let i : Fin d := ⟨0, hd⟩
  have hfr0 := Int.fract_nonneg s
  have hfr1 := Int.fract_lt_one s
  have hWc : ∀ c : ℝ, IsWeakGrad (tst (d := d) i c) (tstG i c) := fun c =>
    isWeakGrad_smooth (tst_smooth i c)
  have hNc : ∀ c : ℝ, sobolevNorm s p (tst (d := d) i c) < ∞ := fun c =>
    aux_finite hd hfr0 hfr1 hp _ (tst_smooth i c) (tst_supp i c)
  have hpt : p ≠ ∞ := by
    rintro rfl
    let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hc0 : ∀ n, 0 < c n := fun n => by positivity
    have hct : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    set χ : E d → ℂ := fun x => (((cut (d := d)) x : ℝ) : ℂ) with hχ
    have hdiff : ∀ n, tst (d := d) i (c n) - tst i 0 = ((c n : ℝ) : ℂ) • χ := by
      intro n; ext x
      simp only [Pi.sub_apply, Pi.smul_apply, tst, hχ, smul_eq_mul]
      push_cast; ring
    have hNχ : sobolevNorm s ∞ χ ≠ ∞ := (aux_finite hd hfr0 hfr1 hp _ cut_smooth cut_supp).ne
    have hlim : Tendsto (fun n => sobolevNorm s ∞ (tst (d := d) i (c n) - tst i 0)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (c n) * sobolevNorm s ∞ χ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hct) (Or.inr hNχ)
        simpa using this
      refine tendsto_sq h1 fun n => ?_
      rw [hdiff]
      have hcn : ((c n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hc0 n).ne'
      refine (aux_smul hcn _ χ).trans (le_of_eq ?_)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc0 n)]
      rfl
    have h2 := hC2 (tst i 0) (tstG i 0) (fun n => tst i (c n)) (fun n => tstG i (c n)) (hWc 0)
      (fun n => hWc _) (hNc 0) (fun n => hNc _) hlim i
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h2) (1 / 2) (by simp)).exists
    have h3 := (aux_ge _ _).trans hn
    set Δ := phaseGrad (tst (d := d) i (c n)) (tstG i (c n)) i - phaseGrad (tst i 0) (tstG i 0) i
      with hΔ
    have hΔm : Measurable Δ := (phase_meas i (c n)).sub (phase_meas i 0)
    have h4 : ∀ᵐ x, ‖Δ x‖ₑ ≤ 1 / 2 := by
      filter_upwards [enorm_ae_le_eLpNormEssSup Δ volume] with x hx
      refine hx.trans ?_
      rwa [eLpNorm_exponent_top hΔm.aestronglyMeasurable] at h3
    set B : Set (E d) := {x | ‖x‖ < 1 ∧ -c n < x i ∧ x i < 0} with hB
    have hcc : Continuous fun x : E d => x i := by fun_prop
    have ho : IsOpen B := IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
      (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    have hc1 : c n ≤ 1 := by
      simp only [c]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne : B.Nonempty := by
      have := hc0 n
      refine ⟨(-(c n / 2) : ℝ) • EuclideanSpace.single i 1, ?_, ?_, ?_⟩
      · rw [single_norm, abs_neg, abs_of_pos (by positivity)]; linarith
      · rw [single_coord]; linarith
      · rw [single_coord]; linarith
    refine (ho.measure_pos volume hne).ne' ?_
    have h5 : ∀ᵐ x, x ∉ B := by
      filter_upwards [h4] with x hx hxB
      obtain ⟨b1, b2, b3⟩ := hxB
      have hb : x ∈ ball (0 : E d) 1 := mem_ball_zero_iff.2 b1
      rw [hΔ, Pi.sub_apply, phase_tst i _ x hb, phase_tst i _ x hb, add_zero,
        Real.sign_of_neg b3, Real.sign_of_pos (by linarith), ← Complex.ofReal_sub, ← ofReal_norm,
        Complex.norm_real] at hx
      have h6 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖(1 : ℝ) - -1‖ := by
        rw [ENNReal.one_le_ofReal]; norm_num
      have h7 := h6.trans hx
      norm_num at h7
    simpa [ae_iff] using h5
  refine ⟨hpt, ?_⟩
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hq0 : 0 < p.toReal := by linarith
  by_contra hsp
  push Not at hsp
  have h1 := hC1 (tst i 0) (tstG i 0) (hWc 0) (hNc 0) i
  have hs0 : ∀ x ∈ ball (0 : E d) 1, phaseGrad (tst (d := d) i 0) (tstG i 0) i x =
      ((Real.sign (x i) : ℝ) : ℂ) := fun x hx => by rw [phase_tst i 0 x hx, add_zero]
  have hm := phase_meas (d := d) i 0
  rw [sobolevNorm] at h1
  rcases Nat.eq_zero_or_pos ⌊s - 1⌋₊ with h0 | h0
  · rw [h0] at h1
    have h2 := (ENNReal.add_lt_top.1 h1).2
    rw [Nat.floor_eq_zero] at h0
    have hfr : Int.fract (s - 1) = s - 1 := by rw [Int.fract_eq_self]; constructor <;> linarith
    rw [hfr] at h2
    have hσ : 0 < s - 1 := by
      have : 0 < 1 / p.toReal := by positivity
      linarith
    have h3 := slob_rpow hσ hp hpt hm
    rw [tot_sign hp1 ?_ i hm hs0] at h3
    · exact ne_top_of_rpow (q := 1) one_pos (by simpa using h2.ne) (by
        by_contra hne
        exact ENNReal.rpow_ne_top_of_nonneg hq0.le hne h3)
    · have : 1 / p.toReal ≤ s - 1 := by linarith
      rw [div_le_iff₀ hq0] at this
      linarith
  · obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm1] at h1
    have h2 := (ENNReal.add_lt_top.1 h1).2
    obtain ⟨g, hg⟩ := iInf_lt_iff.1 h2
    obtain ⟨hg1, _⟩ := iInf_lt_iff.1 hg
    exact no_weakGrad_sign i hm hs0 hg1

end necessity

theorem solution : Statement := by
  intro d s p hd hs hp
  exact ⟨necessity hd hs hp, fun h => sufficiency hd hs hp h.1 h.2⟩
end Swarm
