import Mathlib

namespace Swarm

open Polynomial

/-- `A_{abcd}(x) = x φ_p² φ_q² φ_{pq}^a φ_{pr}^b φ_{qr}^c φ_{pqr}^d` (Definition 6.1 of arXiv:2606.20311). -/
noncomputable def polyA (p q r a b c d : ℕ) : ℤ[X] :=
  X * cyclotomic p ℤ ^ 2 * cyclotomic q ℤ ^ 2 * cyclotomic (p * q) ℤ ^ a *
    cyclotomic (p * r) ℤ ^ b * cyclotomic (q * r) ℤ ^ c * cyclotomic (p * q * r) ℤ ^ d

/-- `B_{abcd}(x) = x φ_r² φ_{pq}^a φ_{pr}^b φ_{qr}^c φ_{pqr}^d` (Definition 6.1 of arXiv:2606.20311). -/
noncomputable def polyB (p q r a b c d : ℕ) : ℤ[X] :=
  X * cyclotomic r ℤ ^ 2 * cyclotomic (p * q) ℤ ^ a *
    cyclotomic (p * r) ℤ ^ b * cyclotomic (q * r) ℤ ^ c * cyclotomic (p * q * r) ℤ ^ d

/-- The exponent vectors `(a,b,c,d)` disposed of by Corollary 6.3 / Proposition 6.4:
`A_{abcd}` is excluded when `a+b+c > 4+d`, and its partner `B_{2-a,2-b,2-c,2-d}` when
`(2-a)+(2-b)+(2-c) > 2+(2-d)`. -/
def Cor63 (a b c d : ℕ) : Prop :=
  a + b + c > 4 + d ∨ (2 - a) + (2 - b) + (2 - c) > 2 + (2 - d)

/-- The rows `(a,b,c,d)` of Table 2 of arXiv:2606.20311, exactly as printed
(the row `2112` is printed twice). -/
def table2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,0,0,0), (2,1,0,1), (2,0,1,1), (2,1,1,1), (2,1,1,2), (2,2,0,2), (2,2,1,2),
   (2,1,1,2), (2,0,2,2), (2,1,2,2), (2,2,2,2), (1,1,1,1)]

/-- Conjecture 6.8 of arXiv:2606.20311 (Fiore, Nasr, Stone, "Dice Relabeling Using
Square-Sided Dice"): for distinct primes `p, q, r` and every exponent vector
`(a,b,c,d) ∈ {0,1,2}^4` not handled by Corollary 6.3 and not listed in Table 2, one of
`A_{abcd}` and `B_{2-a,2-b,2-c,2-d}` has a negative coefficient.
(We omit the extra case `1111` with `p ≠ 2` mentioned in parentheses; this only makes the
statement weaker, so its negation is stronger.) -/
def Statement : Prop :=
  ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    ∀ a b c d : ℕ, a ≤ 2 → b ≤ 2 → c ≤ 2 → d ≤ 2 → ¬ Cor63 a b c d →
      (a, b, c, d) ∉ table2 →
      (∃ n, (polyA p q r a b c d).coeff n < 0) ∨
      (∃ n, (polyB p q r (2 - a) (2 - b) (2 - c) (2 - d)).coeff n < 0)

lemma cyc2 : cyclotomic 2 ℤ = X + 1 := by
  simp

lemma cyc3 : cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
  rw [cyclotomic_prime ℤ 3]; simp [Finset.sum_range_succ]

lemma cyc7 : cyclotomic 7 ℤ = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [cyclotomic_prime ℤ 7]; simp [Finset.sum_range_succ]

lemma cyc_ne (n : ℕ) (_hn : 0 < n) : cyclotomic n ℤ ≠ 0 := cyclotomic_ne_zero n ℤ

lemma cyc6 : cyclotomic 6 ℤ = 1 - X + X ^ 2 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) Nat.prime_two (n := 3) (by norm_num)
  rw [cyc3] at h
  have h' : (1 - X + X ^ 2) * (1 + X + X ^ 2) = cyclotomic 6 ℤ * (1 + X + X ^ 2) := by
    rw [← h]; simp; ring
  exact (mul_right_cancel₀ (by rw [← cyc3]; exact cyc_ne 3 (by norm_num)) h').symm

lemma cyc14 : cyclotomic 14 ℤ = 1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) Nat.prime_two (n := 7) (by norm_num)
  rw [cyc7] at h
  have h' : (1 - X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + X ^ 6) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) =
      cyclotomic 14 ℤ * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) := by
    rw [← h]; simp; ring
  exact (mul_right_cancel₀ (by rw [← cyc7]; exact cyc_ne 7 (by norm_num)) h').symm

lemma cyc21 : cyclotomic 21 ℤ =
    1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) Nat.prime_three (n := 7) (by norm_num)
  rw [cyc7] at h
  have h' : (1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) =
      cyclotomic 21 ℤ * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) := by
    rw [← h]; simp; ring
  exact (mul_right_cancel₀ (by rw [← cyc7]; exact cyc_ne 7 (by norm_num)) h').symm

lemma cyc42 : cyclotomic 42 ℤ =
    1 + X - X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 - X ^ 9 + X ^ 11 + X ^ 12 := by
  have h := cyclotomic_expand_eq_cyclotomic_mul (R := ℤ) Nat.prime_two (n := 21) (by norm_num)
  rw [cyc21] at h
  have h' : (1 + X - X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 - X ^ 9 + X ^ 11 + X ^ 12) *
      (1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12) =
      cyclotomic 42 ℤ * (1 - X + X ^ 3 - X ^ 4 + X ^ 6 - X ^ 8 + X ^ 9 - X ^ 11 + X ^ 12) := by
    rw [← h]; simp; ring
  exact (mul_right_cancel₀ (by rw [← cyc21]; exact cyc_ne 21 (by norm_num)) h').symm

/-- `A_{2211}` for `(p,q,r) = (2,3,7)` is the image of a polynomial over `ℕ`. -/
lemma A_eq : polyA 2 3 7 2 2 1 1 =
    Polynomial.map (Nat.castRingHom ℤ)
      (X * (1 + X ^ 7) * (1 + X ^ 21) * (1 + X ^ 7 + X ^ 14) * (1 + X ^ 2 + X ^ 4)) := by
  simp only [polyA, show (2 * 3 : ℕ) = 6 by rfl, show (2 * 7 : ℕ) = 14 by rfl,
    show (3 * 7 : ℕ) = 21 by rfl, show (2 * 3 * 7 : ℕ) = 42 by rfl,
    cyc2, cyc3, cyc6, cyc14, cyc21, cyc42, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  ring

/-- Explicit form of `B_{0011}` for `(p,q,r) = (2,3,7)`, over `ℕ`. -/
noncomputable def Bnat : ℕ[X] :=
  X * (1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6 + 2 * X ^ 7
    + X ^ 12 + 2 * X ^ 15 + 2 * X ^ 16 + 2 * X ^ 17 + 3 * X ^ 18 + 2 * X ^ 19 + 2 * X ^ 20
    + 2 * X ^ 21 + X ^ 24 + 2 * X ^ 29 + 3 * X ^ 30 + 2 * X ^ 31 + 2 * X ^ 32 + 2 * X ^ 33
    + 2 * X ^ 34 + 2 * X ^ 35 + X ^ 36)

lemma B_eq : polyB 2 3 7 0 0 1 1 = Polynomial.map (Nat.castRingHom ℤ) Bnat := by
  simp only [polyB, Bnat, show (2 * 3 * 7 : ℕ) = 42 by rfl,
    show (3 * 7 : ℕ) = 21 by rfl, cyc7, cyc21, cyc42, pow_zero, mul_one, pow_one,
    Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  ring

lemma nonneg_of_map (P : ℕ[X]) (n : ℕ) : 0 ≤ (Polynomial.map (Nat.castRingHom ℤ) P).coeff n := by
  rw [Polynomial.coeff_map]; exact Int.natCast_nonneg _

theorem solution : ¬ Statement := by
  intro h
  have := h 2 3 7 Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 2 2 1 1 le_rfl le_rfl (by norm_num) (by norm_num)
    (by simp [Cor63]) (by simp [table2])
  rcases this with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [A_eq] at hn; exact absurd hn (not_lt.2 (nonneg_of_map _ n))
  · rw [show (2 - 2 : ℕ) = 0 by rfl, show (2 - 1 : ℕ) = 1 by rfl, B_eq] at hn
    exact absurd hn (not_lt.2 (nonneg_of_map _ n))

end Swarm
