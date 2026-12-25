import Mathlib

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
  rw [geo, ← h, tsum_eq_zero_add' (f := fun n : ℕ => B⁻¹ ^ n) ENNReal.summable]
  simp only [pow_succ, ENNReal.tsum_mul_right, pow_zero]
  rw [add_comm]

lemma one_lt_two_rpow {b : ℝ} (hb : 0 < b) : (1 : ℝ≥0∞) < 2 ^ b :=
  ENNReal.one_lt_rpow (by norm_num) hb

lemma pow_le_of_mem_ball {b : ℝ} (hb : 0 < b) {k : ℕ} {h : X} (hh : h ∈ ball (0 : X) (rr k)) :
    ((2 : ℝ≥0∞) ^ b) ^ k ≤ ‖h‖ₑ ^ (-b) := by
  rw [← ofReal_rr_rpow]
  refine ENNReal.rpow_le_rpow_of_nonpos (by linarith) ?_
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
        refine ENNReal.rpow_le_rpow_of_nonpos (by linarith) ?_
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
          rw [enorm_smul, Real.enorm_eq_ofReal hs.le, ENNReal.mul_rpow_of_ne_zero' , ← mul_assoc]
          sorry
        · rw [Set.indicator_of_notMem hh]; exact zero_le
    _ = (ENNReal.ofReal s ^ b * ENNReal.ofReal |(s ^ Module.finrank ℝ X)⁻¹|) * ∫⁻ h, Ψ h ∂μ := by
        rw [lintegral_const_mul _ (by fun_prop), h1, mul_assoc]
    _ ≤ 1 * ∫⁻ h, Ψ h ∂μ := by
        gcongr
        rw [abs_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hs,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
        rw [mul_inv_le_one₀ (by positivity), ← Real.rpow_natCast]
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

end Core
end Swarm
