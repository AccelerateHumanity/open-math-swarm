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


/-- The power series of `Φ_q^2 Φ_{qp^2}` (i.e. `Q_01 / x`). -/
noncomputable def Aps (p q : ℕ) : PowerSeries ℤ :=
  ((cyclotomic q ℤ ^ 2 * cyclotomic (q*p*p) ℤ : ℤ[X]) : PowerSeries ℤ)

theorem A_rel (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Aps p q * (PowerSeries.X^(q*p) - 1) =
      (PowerSeries.X^q - 1)^2 * (PowerSeries.X^(q*p*p) - 1) * PowerSeries.mk (Hf p) := by
  have a : cyclotomic q ℤ * (X - 1) = X^q - 1 := by
    have := Fact.mk hq; exact cyclotomic_prime_mul_X_sub_one ℤ q
  have hid := poly_id p q hp hq hpq
  have hpoly : cyclotomic q ℤ ^ 2 * cyclotomic (q*p*p) ℤ * ((X-1)^2 * (X^(p*p)-1)) * (X^(q*p)-1)
      = (X^q-1)^2 * (X^(q*p*p)-1) * ((X:ℤ[X])^p - 1) := by
    linear_combination (cyclotomic q ℤ ^ 2 * (X-1)^2) * hid
      + ((X^(q*p*p) - 1) * (X^p - 1)) * (cyclotomic q ℤ * (X - 1) + X^q - 1) * a
  have hps := congrArg (fun f : ℤ[X] => (f : PowerSeries ℤ)) hpoly
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_X,
    Polynomial.coe_one] at hps
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hS : PowerSeries.mk (Hf p) * ((PowerSeries.X - 1)^2 * (PowerSeries.X^(p*p) - 1))
      = (PowerSeries.X : PowerSeries ℤ)^p - 1 := by
    linear_combination ((PowerSeries.X - 1)^2) * S_series p hp1 - G_series p hp1
  have hD : ((PowerSeries.X : PowerSeries ℤ) - 1)^2 * (PowerSeries.X^(p*p) - 1) ≠ 0 := by
    intro h
    have h2 := hS
    rw [h, mul_zero] at h2
    have h3 := congrArg (PowerSeries.coeff 0) h2
    simp [zero_pow hp.ne_zero] at h3
  apply mul_right_cancel₀ hD
  unfold Aps
  simp only [Polynomial.coe_mul, Polynomial.coe_pow]
  linear_combination hps - (PowerSeries.X^q - 1)^2 * (PowerSeries.X^(q*p*p) - 1) * hS

/-- The candidate value of the `k`-th coefficient of `Q_01 / x` for `k < pq`. -/
def cf (p q k : ℕ) : ℤ :=
  Hf p k - 2 * (if q ≤ k then Hf p (k - q) else 0) + (if 2 * q ≤ k then Hf p (k - 2 * q) else 0)

theorem coeff_A (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) (hk : k < q * p) :
    PowerSeries.coeff k (Aps p q) = cf p q k := by
  have h := congrArg (PowerSeries.coeff k) (A_rel p q hp hq hpq)
  have hpp : q * p ≤ q * p * p := Nat.le_mul_of_pos_right _ hp.pos
  rw [show Aps p q * (PowerSeries.X^(q*p) - 1) = Aps p q * PowerSeries.X^(q*p) - Aps p q by ring,
    show ((PowerSeries.X : PowerSeries ℤ)^q - 1)^2 * (PowerSeries.X^(q*p*p) - 1) * PowerSeries.mk (Hf p)
      = (PowerSeries.mk (Hf p) * PowerSeries.X^(2*q) - PowerSeries.mk (Hf p) * PowerSeries.X^q
          - PowerSeries.mk (Hf p) * PowerSeries.X^q + PowerSeries.mk (Hf p)) * PowerSeries.X^(q*p*p)
        - (PowerSeries.mk (Hf p) * PowerSeries.X^(2*q) - PowerSeries.mk (Hf p) * PowerSeries.X^q
          - PowerSeries.mk (Hf p) * PowerSeries.X^q + PowerSeries.mk (Hf p)) by ring] at h
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk] at h
  rw [if_neg (show ¬ q * p ≤ k by omega), if_neg (show ¬ q * p * p ≤ k by omega)] at h
  unfold cf
  split_ifs at h ⊢ <;> linarith

/-- For `p = 2`: closed form of all coefficients of `Q_01 / x`. -/
def cf2 (q k : ℕ) : ℤ :=
  Hf 2 k - 2 * (if q ≤ k then Hf 2 (k - q) else 0) + 2 * (if 2 * q ≤ k then Hf 2 (k - 2 * q) else 0)
   - 2 * (if 3 * q ≤ k then Hf 2 (k - 3 * q) else 0) + (if 4 * q ≤ k then Hf 2 (k - 4 * q) else 0)

theorem coeff_A2 (q : ℕ) (hq : q.Prime) (hpq : 2 ≠ q) (k : ℕ) :
    PowerSeries.coeff k (Aps 2 q) = cf2 q k := by
  have h := A_rel 2 q Nat.prime_two hq hpq
  have hne : (PowerSeries.X : PowerSeries ℤ)^(q*2) - 1 ≠ 0 := by
    intro h0
    have h3 := congrArg (PowerSeries.coeff 0) h0
    simp [zero_pow (Nat.mul_ne_zero hq.ne_zero two_ne_zero)] at h3
  have h2 : Aps 2 q = PowerSeries.mk (Hf 2) * PowerSeries.X^(4*q) - PowerSeries.mk (Hf 2) * PowerSeries.X^(3*q)
      - PowerSeries.mk (Hf 2) * PowerSeries.X^(3*q) + PowerSeries.mk (Hf 2) * PowerSeries.X^(2*q)
      + PowerSeries.mk (Hf 2) * PowerSeries.X^(2*q) - PowerSeries.mk (Hf 2) * PowerSeries.X^q
      - PowerSeries.mk (Hf 2) * PowerSeries.X^q + PowerSeries.mk (Hf 2) := by
    apply mul_right_cancel₀ hne
    linear_combination h
  rw [h2]
  simp only [map_sub, map_add, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  unfold cf2
  split_ifs <;> linarith

end Swarm
