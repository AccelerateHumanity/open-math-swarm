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

end Swarm
