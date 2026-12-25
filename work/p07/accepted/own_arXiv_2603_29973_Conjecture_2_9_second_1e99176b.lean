import Mathlib

namespace Swarm

open Polynomial

/-- The generalized central trinomial coefficient `T_n(b,c)`: the coefficient of `x^n`
in `(x^2 + b x + c)^n`. -/
noncomputable def T (n : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n

/-- Conjecture 2.9, second part, of Z.-W. Sun, "Various conjectural series identities",
arXiv:2603.29973 (v3): for any prime `p ≡ 3 (mod 4)`,
`∑_{k=0}^{p-1} k * binom(2k,k) * T_k(13,12) * T_{2k}(7,3) / 74^{2k} ≡ 0 (mod p)`.
Since `p` is odd and `p ≠ 37`, `74` is invertible mod `p`, so the congruence (read in the
`p`-local integers) is the vanishing of the corresponding sum in `ZMod p`. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    (∑ k ∈ Finset.range p,
      ((k * (2 * k).choose k : ℕ) : ZMod p) * (T k 13 12 : ZMod p) * (T (2 * k) 7 3 : ZMod p)
        * ((74 : ZMod p) ^ (2 * k))⁻¹) = 0

lemma T_one : T 1 13 12 = 13 := by
  simp [T, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

lemma T_two : T 2 7 3 = 55 := by
  have h : (X ^ 2 + C (7:ℤ) * X + C 3 : ℤ[X]) ^ 2
      = X ^ 4 + 14 * X ^ 3 + 55 * X ^ 2 + 42 * X + 9 := by
    rw [show (C (7:ℤ) : ℤ[X]) = 7 from map_ofNat C 7, show (C (3:ℤ) : ℤ[X]) = 3 from map_ofNat C 3]
    ring
  unfold T
  rw [h]
  rw [coeff_add, coeff_add, coeff_add, coeff_add]
  rw [show (14 : ℤ[X]) = C 14 from (map_ofNat C 14).symm, show (55 : ℤ[X]) = C 55 from (map_ofNat C 55).symm,
    show (42 : ℤ[X]) = C 42 from (map_ofNat C 42).symm, show (9 : ℤ[X]) = C 9 from (map_ofNat C 9).symm]
  simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

/-- The statement fails at `p = 3`: the sum is `2` in `ZMod 3`. -/
theorem solution : ¬ Statement := by
  intro h
  have h3 := h 3 Nat.prime_three (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
  have hc : ((2 * (2 * 2).choose 2 : ℕ) : ZMod 3) = 0 := by decide
  have h0 : ((0 * (2 * 0).choose 0 : ℕ) : ZMod 3) = 0 := by decide
  rw [hc, h0, show 2 * 1 = 2 from rfl, T_one, T_two] at h3
  simp only [zero_mul, zero_add, add_zero] at h3
  norm_num at h3
  revert h3
  decide

end Swarm
