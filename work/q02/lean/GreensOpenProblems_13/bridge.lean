import FormalConjectures.GreensOpenProblems.«13»

/-! Conditional bridges. The hypotheses `ColoringTheorem` and `RuzsaProblem` restate theorems of the
solved-conjectures project (Cinna Davis); they are NOT proved here. -/

namespace Swarm
open Finset Filter Green13
open scoped Topology BigOperators

def AtMostOneRepeatedPair (H N : ℕ) (χ : ℤ → ℕ) : Prop :=
  ∀ u d : ℤ, d ≠ 0 → ∀ i j i' j' : ℕ, i < j → j ≤ H → i' < j' → j' ≤ H →
    (1 ≤ u + i * d ∧ u + i * d ≤ N) → (1 ≤ u + j * d ∧ u + j * d ≤ N) →
    (1 ≤ u + i' * d ∧ u + i' * d ≤ N) → (1 ≤ u + j' * d ∧ u + j' * d ≤ N) →
    χ (u + i * d) = χ (u + j * d) → χ (u + i' * d) = χ (u + j' * d) →
    i = i' ∧ j = j'

def ColoringTheorem : Prop :=
  ∀ H : ℕ, 3 ≤ H → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (χ : ℤ → ℕ), (∀ x : ℤ, 1 ≤ x → x ≤ N → χ x < K) ∧
      (K : ℝ) ≤ Real.exp (C * Real.log N / Real.log (Real.log N)) ∧
      AtMostOneRepeatedPair H N χ

theorem symmetric_of_coloring (h : ColoringTheorem) : SymmetricColouringConjecture := by
  intro ε hε
  obtain ⟨C, hC, N₀, h⟩ := h 3 le_rfl
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, h₁⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (max 1 (C / ε))))
  refine ⟨max N₀ (max N₁ 1), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨K, χ, hχ, hK, hp⟩ := h N hN0
  have hK0 : 0 < K := (Nat.zero_le _).trans_lt (hχ 1 le_rfl (by exact_mod_cast hN2))
  have hL := h₁ N hN1
  have hL0 : 0 < Real.log (Real.log N) := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hL)
  have hL1 : C ≤ Real.log (Real.log N) * ε := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hL)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hNr
  refine ⟨K, hK.trans ?_, fun n => if hn : χ n < K then ⟨χ n, hn⟩ else ⟨0, hK0⟩, ?_⟩
  · rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ hL0]
    nlinarith [mul_le_mul_of_nonneg_left hL1 hlog]
  · intro n d hn hd hnd ⟨h03, h12⟩
    have a0 := hχ (n : ℤ) (by omega) (by omega)
    have a1 := hχ ((n + d : ℕ) : ℤ) (by omega) (by omega)
    have a2 := hχ ((n + 2 * d : ℕ) : ℤ) (by omega) (by omega)
    have a3 := hχ ((n + 3 * d : ℕ) : ℤ) (by omega) (by omega)
    simp only [a0, a1, a2, a3, dite_true, Fin.mk.injEq] at h03 h12
    have := hp n d (by omega) 0 3 1 2 (by omega) (by omega) (by omega) (by omega)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
      (by push_cast at h03 ⊢; simpa using h03) (by push_cast at h12 ⊢; simpa using h12)
    omega

noncomputable def ind {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ A then 1 else 0

noncomputable def patternDensity {n : ℕ} (a : Fin 4 → ℤ) (A : Finset (ZMod (n+1))) : ℝ :=
  𝔼 d : ZMod (n+1), 𝔼 x : ZMod (n+1), ∏ i, ind A (x + a i * d)

noncomputable def coefficient {n : ℕ} (A : Finset (ZMod (n+1))) (r : ZMod (n+1)) : ℂ :=
  𝔼 x, (ind A x : ℂ) * ZMod.stdAddChar (x*r)

def RuzsaProblem : Prop :=
  ∀ b : ℝ, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ A : ∀ n : ℕ, Finset (ZMod (n+1)),
    (∀ n, (A n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧
    Tendsto (fun n => ∑ r : ZMod (n+1) with r ≠ 0, ‖coefficient (A n) r‖^4) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, patternDensity (fun i : Fin 4 => (i.val : ℤ)) (A n) < α ^ b)

theorem density_eq {n : ℕ} (A : Finset (ZMod (n+1))) :
    patternDensity (fun i : Fin 4 => (i.val : ℤ)) A * ((n+1 : ℕ) : ℝ)^2 = fourAPCount A := by
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold patternDensity fourAPCount
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div]
  rw [div_div, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hn), Finset.card_filter,
    ← univ_product_univ, Finset.sum_product_right]
  push_cast
  refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_four, ind]
  by_cases h0 : x ∈ A <;> by_cases h1 : x + d ∈ A <;> by_cases h2 : x + 2 * d ∈ A <;>
    by_cases h3 : x + 3 * d ∈ A <;> simp [h0, h1, h2, h3]

theorem coefficient_eq {n : ℕ} (A : Finset (ZMod (n+1))) (r : ZMod (n+1)) :
    ∑ x ∈ A, ZMod.stdAddChar (r * x) = coefficient A r * ((n+1 : ℕ) : ℂ) := by
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold coefficient
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_mul_cancel₀ _ hn]
  simp [ind, mul_comm, apply_ite (Complex.ofReal), ite_mul, Finset.sum_ite_mem]

theorem not_many_of_ruzsa (h : RuzsaProblem) (C : ℝ) : ¬ ManyFourAPs C := by
  rintro ⟨c, hc, hm⟩
  have e1 : ∀ᶠ α : ℝ in 𝓝[>] 0, α < min 1 c :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos hc))
  obtain ⟨α, ⟨A, hA, hu, hp⟩, hα, hα0⟩ :=
    ((h (C+1)).and (e1.and self_mem_nhdsWithin)).exists
  have hα0 : 0 < α := hα0
  have hα1 : α < 1 := hα.trans_le (min_le_left _ _)
  have hαc : α < c := hα.trans_le (min_le_right _ _)
  obtain ⟨η, hη, N₀, hm⟩ := hm α hα0 hα1.le
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hp.and (hu.eventually (gt_mem_nhds
    (show (0:ℝ) < η^4 by positivity)))).and (eventually_ge_atTop N₀)).exists
  have hN : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have key := hm (n+1) (by omega) (A n) (by rw [hA]; exact Nat.le_ceil _) (by
    intro r hr
    rw [coefficient_eq, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have hs := single_le_sum (f := fun r => ‖coefficient (A n) r‖^4)
      (s := univ.filter fun r : ZMod (n+1) => r ≠ 0) (fun _ _ => by positivity)
      (mem_filter.2 ⟨mem_univ r, hr⟩)
    exact (lt_of_pow_lt_pow_left₀ 4 hη.le (hs.trans_lt hn2)).le)
  rw [← density_eq] at key
  have h2 := le_of_mul_le_mul_right key (by positivity)
  have h3 : α ^ (C+1) = α * α ^ C := by rw [Real.rpow_add hα0, Real.rpow_one, mul_comm]
  have h4 : 0 < α ^ C := Real.rpow_pos_of_pos hα0 C
  rw [h3] at hn1
  nlinarith

theorem not_green_13 (h : RuzsaProblem) : ¬ (type_of% @Green13.green_13) :=
  not_many_of_ruzsa h 100

theorem not_some_exponent (h : RuzsaProblem) :
    ¬ (type_of% @Green13.green_13.variants.some_exponent) :=
  fun ⟨C, hC⟩ => not_many_of_ruzsa h C hC

theorem symmetricColouring (h : ColoringTheorem) :
    type_of% @Green13.green_13.variants.symmetricColouringConjecture := symmetric_of_coloring h

#print axioms not_some_exponent
#print axioms symmetricColouring
end Swarm
