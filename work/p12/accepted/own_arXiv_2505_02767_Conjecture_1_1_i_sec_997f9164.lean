import Mathlib

namespace Swarm

open Polynomial Finset

/-- A sequence `(P n)` of polynomials with integer coefficients is *q-log-convex* if for every
positive integer `n` all coefficients of `P (n-1) * P (n+1) - (P n)^2` are nonnegative. -/
def QLogConvex (P : ℕ → ℤ[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, 0 ≤ (P (n - 1) * P (n + 1) - P n ^ 2).coeff j

/-- The polynomial `∑_{k=0}^n C(n+k,k)^m q^k`. -/
noncomputable def sunPoly (m n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C (((n + k).choose k : ℤ) ^ m) * X ^ k

/-- Z.-W. Sun, "A family of polynomials and related congruences and series", arXiv:2505.02767,
Conjecture 1.1(i), second assertion: for each integer `m ≥ 2` the sequence
`(∑_{k=0}^n C(n+k,k)^m q^k)_{n ≥ 0}` is q-log-convex. -/
def Statement : Prop := ∀ m : ℕ, 2 ≤ m → QLogConvex (sunPoly m)

theorem coeff_sunPoly (m n j : ℕ) (hj : j ≤ n) :
    (sunPoly m n).coeff j = ((n + j).choose j : ℤ) ^ m := by
  unfold sunPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_of_le hj]

/-- The coefficient of `q^2` in `P_22 P_24 - P_23^2`. -/
theorem coeff_two (m : ℕ) :
    (sunPoly m 22 * sunPoly m 24 - sunPoly m 23 ^ 2).coeff 2 =
      276 ^ m + 325 ^ m - 2 * 300 ^ m + 575 ^ m - 576 ^ m := by
  have h2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have c1 : (24 : ℕ).choose 2 = 276 := by decide
  have c2 : (25 : ℕ).choose 2 = 300 := by decide
  have c3 : (26 : ℕ).choose 2 = 325 := by decide
  have e1 : (575 : ℤ) ^ m = 23 ^ m * 25 ^ m := by rw [← mul_pow]; norm_num
  have e2 : (576 : ℤ) ^ m = 24 ^ m * 24 ^ m := by rw [← mul_pow]; norm_num
  rw [pow_two, coeff_sub, coeff_mul, coeff_mul, h2]
  simp [coeff_sunPoly, c1, c2, c3, e1, e2]
  ring

theorem aux (m : ℕ) (hm : 5 ≤ m) :
    (50 : ℤ) * 300 ^ m ≤ 251 * (576 ^ m - 575 ^ m) ∧
      (276 : ℤ) ^ m + 325 ^ m - 2 * 300 ^ m < 576 ^ m - 575 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    obtain ⟨h1, h2⟩ := ih
    have p1 : (0 : ℤ) < 276 ^ m := by positivity
    have p2 : (0 : ℤ) < 300 ^ m := by positivity
    have p3 : (0 : ℤ) < 575 ^ m := by positivity
    simp only [pow_succ]
    constructor <;> linarith

/-- For every `m ≥ 4` the coefficient of `q^2` in `P_22 P_24 - P_23^2` is negative. -/
theorem coeff_two_neg (m : ℕ) (hm : 4 ≤ m) :
    (sunPoly m 22 * sunPoly m 24 - sunPoly m 23 ^ 2).coeff 2 < 0 := by
  rw [coeff_two]
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h; norm_num
  · have := (aux m h).2
    linarith

/-- The sequence fails to be q-log-convex for every `m ≥ 4`. -/
theorem not_qLogConvex (m : ℕ) (hm : 4 ≤ m) : ¬ QLogConvex (sunPoly m) := fun h =>
  absurd (h 23 (by norm_num) 2) (not_le.mpr (coeff_two_neg m hm))

theorem solution : ¬ Statement := fun h => not_qLogConvex 4 le_rfl (h 4 (by norm_num))

end Swarm
