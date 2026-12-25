import Mathlib

namespace Swarm

open Filter Topology

/-- The `k`-th term of the series in (3.5), exactly as printed:
`binom(2k,k)^2 binom(3k,k) / (-8640)^k * ((9k+1)(H_{2k} - 2 H_k) - (27k+13)/(6k+3))`,
where `H_n = 1 + 1/2 + ... + 1/n` is Mathlib's `harmonic n`. -/
noncomputable def term (k : ℕ) : ℝ :=
  (((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (-8640 : ℝ) ^ k *
    ((9 * (k : ℝ) + 1) * (((harmonic (2 * k) : ℚ) : ℝ) - 2 * ((harmonic k : ℚ) : ℝ))
      - (27 * (k : ℝ) + 13) / (6 * (k : ℝ) + 3))

/-- Identity (3.5) of Conjecture 3.3 in Zhi-Wei Sun, "Various conjectural series identities",
arXiv:2603.29973v3, as printed (with a minus sign before `(27k+13)/(6k+3)`): the series
`∑_{k ≥ 0} term k` converges to `48 log 3 / (√15 π)`. Convergence is stated in the usual sense,
as the limit of partial sums. -/
def Statement : Prop :=
  Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, term k) atTop
    (𝓝 (48 * Real.log 3 / (Real.sqrt 15 * Real.pi)))

lemma harmonic_bounds (n : ℕ) : 0 ≤ ((harmonic n : ℚ) : ℝ) ∧ ((harmonic n : ℚ) : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have h1 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    constructor <;> linarith [ih.1, ih.2]

lemma poly_bound (k : ℕ) (hk : 1 ≤ k) :
    18 * (k : ℝ) ^ 2 + 2 * k + 5 ≤ 7 * (4 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [pow_succ (4 : ℝ) k]
    push_cast
    nlinarith

lemma coeff_bound (k : ℕ) :
    |(((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)) / (-8640 : ℝ) ^ k|
      ≤ (2 / 135 : ℝ) ^ k := by
  have h1 : ((2 * k).choose k : ℝ) ≤ 4 ^ k := by
    have := Nat.choose_le_two_pow (2 * k) k
    rw [pow_mul] at this
    exact_mod_cast this
  have h2 : ((3 * k).choose k : ℝ) ≤ 8 ^ k := by
    have := Nat.choose_le_two_pow (3 * k) k
    rw [pow_mul] at this
    exact_mod_cast this
  have e : |(-8640 : ℝ) ^ k| = 8640 ^ k := by
    rw [abs_pow]; norm_num
  rw [abs_div, e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), ← mul_pow]
  calc ((2 * k).choose k : ℝ) ^ 2 * ((3 * k).choose k : ℝ)
      ≤ (4 ^ k) ^ 2 * 8 ^ k := by gcongr
    _ = (2 / 135 * 8640 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num

lemma bracket_bound (k : ℕ) :
    |(9 * (k : ℝ) + 1) * (((harmonic (2 * k) : ℚ) : ℝ) - 2 * ((harmonic k : ℚ) : ℝ))
      - (27 * (k : ℝ) + 13) / (6 * (k : ℝ) + 3)| ≤ 18 * (k : ℝ) ^ 2 + 2 * k + 5 := by
  obtain ⟨a1, a2⟩ := harmonic_bounds (2 * k)
  obtain ⟨b1, b2⟩ := harmonic_bounds k
  push_cast at a2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have c1 : 0 ≤ (27 * (k : ℝ) + 13) / (6 * (k : ℝ) + 3) := by positivity
  have c2 : (27 * (k : ℝ) + 13) / (6 * (k : ℝ) + 3) ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have d : |((harmonic (2 * k) : ℚ) : ℝ) - 2 * ((harmonic k : ℚ) : ℝ)| ≤ 2 * k := by
    rw [abs_le]; constructor <;> linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg c1, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 9 * (k : ℝ) + 1)]
  have := mul_le_mul_of_nonneg_left d (by positivity : (0 : ℝ) ≤ 9 * (k : ℝ) + 1)
  nlinarith

lemma term_bound (k : ℕ) (hk : 1 ≤ k) : term k ≤ 7 * (8 / 135 : ℝ) ^ k := by
  refine (le_abs_self _).trans ?_
  unfold term
  rw [abs_mul]
  calc _ ≤ (2 / 135 : ℝ) ^ k * (7 * (4 : ℝ) ^ k) :=
        mul_le_mul (coeff_bound k) ((bracket_bound k).trans (poly_bound k hk))
          (abs_nonneg _) (by positivity)
    _ = 7 * (8 / 135 : ℝ) ^ k := by
      rw [mul_left_comm, ← mul_pow]; norm_num

lemma term_zero : term 0 = -13 / 3 := by
  simp [term]; norm_num

/-- All partial sums with at least one term are at most `-23/6`. -/
lemma partial_bound (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), term k ≤ -23 / 6 - 1 / 2 * (8 / 135 : ℝ) ^ n := by
  induction n with
  | zero => simp [term_zero]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := term_bound (n + 1) (by omega)
    have hp : (0 : ℝ) ≤ (8 / 135 : ℝ) ^ n := by positivity
    rw [pow_succ] at this ⊢
    nlinarith

/-- The identity (3.5) is false as printed: the partial sums stay below `-23/6`, while the
right-hand side is positive. -/
theorem solution : ¬ Statement := by
  intro h
  have h' := h.comp (tendsto_add_atTop_nat 1)
  have hle : 48 * Real.log 3 / (Real.sqrt 15 * Real.pi) ≤ (-23 / 6 : ℝ) := by
    refine le_of_tendsto' h' fun n => ?_
    have := partial_bound n
    have hp : (0 : ℝ) ≤ (8 / 135 : ℝ) ^ n := by positivity
    simp only [Function.comp]
    linarith
  have hpos : 0 < 48 * Real.log 3 / (Real.sqrt 15 * Real.pi) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  linarith

end Swarm
