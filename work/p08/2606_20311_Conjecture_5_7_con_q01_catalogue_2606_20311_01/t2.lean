import Mathlib
open Polynomial
namespace Swarm

theorem poly_id (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (q*p*p) ℤ * ((X:ℤ[X])^(q*p) - 1) * (X^(p*p) - 1) = (X^(q*p*p) - 1) * (X^p - 1) := by
  have a : cyclotomic q ℤ * (X - 1) = X^q - 1 := by
    have := Fact.mk hq; exact cyclotomic_prime_mul_X_sub_one ℤ q
  have hnd : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have b := cyclotomic_expand_eq_cyclotomic_mul hp hnd ℤ
  have c := cyclotomic_expand_eq_cyclotomic hp (dvd_mul_left p q) ℤ
  have a' := congrArg (expand ℤ p) a
  simp only [map_sub, map_mul, map_pow, expand_X, map_one, b] at a'
  have d : cyclotomic (q*p) ℤ * (X^q-1) * (X^p - 1) = (X^(q*p)-1)*(X-1) := by
    rw [← a]; rw [pow_mul] at *; linear_combination (X-1) * a'
  have d' := congrArg (expand ℤ p) d
  simp only [map_sub, map_mul, map_pow, expand_X, map_one, c] at d'
  rw [← pow_mul, ← pow_mul, ← pow_mul] at d'
  rw [show p*(q*p) = q*p*p by ring, show p*q = q*p by ring] at d'
  exact d'


/-- Coefficients of `(1 - X^p)/(1 - X)^2`. -/
def Gf (p n : ℕ) : ℤ := min ((n:ℤ) + 1) p

/-- Coefficients of `(1 - X^p)/((1 - X)^2 (1 - X^(p*p)))`. -/
def Hf (p n : ℕ) : ℤ := p * ((n / (p*p) : ℕ) : ℤ) + min (((n % (p*p) : ℕ) : ℤ) + 1) p

open PowerSeries in
theorem G_series (p : ℕ) (hp : 1 ≤ p) :
    PowerSeries.mk (Gf p) * (PowerSeries.X - 1)^2 = 1 - PowerSeries.X^p := by
  rw [show PowerSeries.mk (Gf p) * (PowerSeries.X - 1)^2 = PowerSeries.mk (Gf p) * PowerSeries.X^2
      - PowerSeries.mk (Gf p) * PowerSeries.X^1 - PowerSeries.mk (Gf p) * PowerSeries.X^1
      + PowerSeries.mk (Gf p) by ring]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', coeff_mk, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  unfold Gf
  split_ifs <;> omega

open PowerSeries in
theorem S_series (p : ℕ) (hp : 1 ≤ p) :
    PowerSeries.mk (Hf p) * (PowerSeries.X^(p*p) - 1) = - PowerSeries.mk (Gf p) := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, map_neg, PowerSeries.coeff_mul_X_pow', coeff_mk]
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hle : p ≤ p * p := Nat.le_mul_of_pos_left p hp
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + p * p := ⟨n - p*p, by omega⟩
    rw [Nat.add_sub_cancel]
    unfold Hf Gf
    rw [Nat.add_div_right _ hpp, Nat.add_mod_right]
    push_cast
    have : ((p:ℤ)) ≤ (p:ℤ) * p := by exact_mod_cast hle
    rw [mul_add, mul_one]
    omega
  · unfold Hf Gf
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    push_cast; omega

end Swarm
