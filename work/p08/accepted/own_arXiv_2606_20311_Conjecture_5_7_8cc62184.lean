import Mathlib

/-!
# arXiv:2606.20311, Conjecture 5.7 (Fiore, Nasr, Stone, "Dice Relabeling Using Square-Sided Dice")

For distinct primes `p, q` let `Q_01(x) = x * Φ_q(x)^2 * Φ_{p^2 q}(x)`.
Conjecture 5.7: `Q_01` has nonnegative coefficients if and only if `p = 2` and `q ≡ 1 (mod 4)`.

Proof idea: `Q_01/x * (1-x)^2 (1-x^{p^2}) (1-x^{pq}) = (1-x^q)^2 (1-x^p) (1-x^{p^2 q})`, so in the ring of
power series `Q_01/x * (1-x^{pq}) = (1-x^q)^2 (1-x^{p^2 q}) * H` where `H` has the explicit coefficients
`Hf p n = p * (n / p^2) + min (n % p^2 + 1) p`. This gives every coefficient of `Q_01/x` below degree `pq`
(and for `p = 2` all coefficients), and an explicit negative coefficient is exhibited for every odd `p`.
-/

open Polynomial

namespace Swarm

/-- The polynomial `Q_01(x) = x Φ_q(x)^2 Φ_{p^2 q}(x)` of the paper, with integer coefficients. -/
noncomputable def Q01 (p q : ℕ) : ℤ[X] := X * cyclotomic q ℤ ^ 2 * cyclotomic (p ^ 2 * q) ℤ

/-- Conjecture 5.7 of arXiv:2606.20311 (Fiore, Nasr, Stone): for distinct primes `p` and `q`,
`Q_01 = x Φ_q^2 Φ_{p^2 q}` has nonnegative coefficients if and only if `p = 2` and `q ≡ 1 (mod 4)`. -/
def Statement : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ((∀ n : ℕ, 0 ≤ (Q01 p q).coeff n) ↔ (p = 2 ∧ q % 4 = 1))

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


theorem cf2_nonneg (q k : ℕ) (hq : q % 4 = 1) : 0 ≤ cf2 q k := by
  unfold cf2 Hf
  norm_num
  split_ifs <;> omega

theorem cf2_neg (q : ℕ) (hq : q % 4 = 3) : cf2 q (2 * q - 2) < 0 := by
  unfold cf2 Hf
  norm_num
  split_ifs <;> omega

theorem H_eq (p a b n : ℕ) (hp : 0 < p) (hn : n = p * p * a + b) (hb : b < p * p) :
    Hf p n = (p:ℤ) * a + min ((b:ℤ) + 1) p := by
  subst hn
  unfold Hf
  rw [Nat.mul_add_div (Nat.mul_pos hp hp), Nat.mul_add_mod, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]
  push_cast; ring

theorem H_small (p n : ℕ) (hp : 0 < p) (hn : n < p * p) : Hf p n = min ((n:ℤ) + 1) p := by
  rw [H_eq p 0 n n hp (by ring) hn]; ring

theorem odd_neg (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (h2 : p ≠ 2) :
    ∃ k, k < q * p ∧ cf p q k < 0 := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two h2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq2 := hq.two_le
  have hp0 : 0 < p := by omega
  have hPp : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  have hqp : q * 3 ≤ q * p := Nat.mul_le_mul_left q hp3
  have hqp2 : 2 * p ≤ q * p := Nat.mul_le_mul_right p hq2
  by_cases hB : 2 * q < p
  · refine ⟨p, by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega), H_small p p hp0 (by omega),
      H_small p (p - q) hp0 (by omega), H_small p (p - 2 * q) hp0 (by omega)]
    push_cast [show q ≤ p by omega, show 2 * q ≤ p by omega]
    omega
  by_cases hA : q + m < p * p
  · refine ⟨q + m, by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_neg (by omega), H_small p (q + m) hp0 hA,
      H_small p (q + m - q) hp0 (by omega)]
    push_cast [show q ≤ q + m by omega]
    omega
  -- large q
  have hbig : 2 * q + p * p ≤ q * p := by
    by_cases hp3' : p = 3
    · subst hp3'
      have hq8 : q ≠ 8 := by rintro rfl; norm_num at hq
      omega
    · have hp5 : 5 ≤ p := by omega
      have h5 : q * 5 ≤ q * p := Nat.mul_le_mul_left q hp5
      have h6 : 5 * p ≤ p * p := Nat.mul_le_mul_right p hp5
      omega
  have hPpos : 0 < p * p := Nat.mul_pos hp0 hp0
  obtain ⟨a, t, hqat, htP, ht0⟩ : ∃ a t, q = p * p * a + t ∧ t < p * p ∧ t ≠ 0 := by
    refine ⟨q / (p * p), q % (p * p), (Nat.div_add_mod q (p * p)).symm, Nat.mod_lt q hPpos, ?_⟩
    intro h0
    have hdvd : p ∣ q := Dvd.dvd.trans (dvd_mul_right p p) (Nat.dvd_of_mod_eq_zero h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd)
  have e1 : p * p * (2 * a) = 2 * (p * p * a) := by ring
  have e2 : p * p * (a + 1) = p * p * a + p * p := by ring
  have e3 : p * p * (2 * a + 1) = 2 * (p * p * a) + p * p := by ring
  have e4 : p * p * (2 * a + 2) = 2 * (p * p * a) + 2 * (p * p) := by ring
  have f1 : (p:ℤ) * ((2 * a : ℕ) : ℤ) = 2 * ((p:ℤ) * a) := by push_cast; ring
  have f2 : (p:ℤ) * ((a + 1 : ℕ) : ℤ) = (p:ℤ) * a + p := by push_cast; ring
  have f3 : (p:ℤ) * ((2 * a + 1 : ℕ) : ℤ) = 2 * ((p:ℤ) * a) + p := by push_cast; ring
  have f4 : (p:ℤ) * ((2 * a + 2 : ℕ) : ℤ) = 2 * ((p:ℤ) * a) + 2 * p := by push_cast; ring
  by_cases h1 : t < p
  · refine ⟨q + p * p * a + (p - 1), by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega),
      H_eq p (2 * a) (t + (p - 1)) _ hp0 (by omega) (by omega),
      H_eq p a (p - 1) _ hp0 (by omega) (by omega),
      H_small p _ hp0 (show q + p * p * a + (p - 1) - 2 * q < p * p by omega), f1]
    have : ((q + p * p * a + (p - 1) - 2 * q : ℕ) : ℤ) = (p:ℤ) - 1 - t := by omega
    rw [this]
    omega
  by_cases h3 : t + (p - 1) < p * p
  · refine ⟨q + p * p * a + p * p + (p - 1), by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega),
      H_eq p (2 * a + 1) (t + (p - 1)) _ hp0 (by omega) (by omega),
      H_eq p (a + 1) (p - 1) _ hp0 (by omega) (by omega),
      H_small p _ hp0 (show q + p * p * a + p * p + (p - 1) - 2 * q < p * p by omega), f2, f3]
    have : ((q + p * p * a + p * p + (p - 1) - 2 * q : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) + p - 1 - t := by
      omega
    rw [this]
    omega
  · refine ⟨q + p * p * a + p * p + (p - 1), by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega),
      H_eq p (2 * a + 2) (t + (p - 1) - p * p) _ hp0 (by omega) (by omega),
      H_eq p (a + 1) (p - 1) _ hp0 (by omega) (by omega),
      H_small p _ hp0 (show q + p * p * a + p * p + (p - 1) - 2 * q < p * p by omega), f2, f4]
    have : ((q + p * p * a + p * p + (p - 1) - 2 * q : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) + p - 1 - t := by
      omega
    rw [this]
    omega


theorem coeffQ (p q k : ℕ) : (Q01 p q).coeff (k + 1) = PowerSeries.coeff k (Aps p q) := by
  unfold Q01 Aps
  rw [Polynomial.coeff_coe, show p ^ 2 * q = q * p * p by ring, mul_assoc, Polynomial.coeff_X_mul]

theorem solution : Statement := by
  intro p q hp hq hpq
  constructor
  · intro hnn
    by_cases h2 : p = 2
    · subst h2
      refine ⟨rfl, ?_⟩
      have hodd : q % 2 = 1 := Nat.odd_iff.mp (hq.eq_two_or_odd'.resolve_left (Ne.symm hpq))
      by_contra h
      have h3 : q % 4 = 3 := by omega
      have := hnn (2 * q - 2 + 1)
      rw [coeffQ, coeff_A2 q hq hpq] at this
      exact absurd this (not_le.mpr (cf2_neg q h3))
    · obtain ⟨k, hk, hc⟩ := odd_neg p q hp hq hpq h2
      have := hnn (k + 1)
      rw [coeffQ, coeff_A p q hp hq hpq k hk] at this
      linarith
  · rintro ⟨rfl, h1⟩ n
    cases n with
    | zero => simp [Q01, mul_assoc]
    | succ k =>
      rw [coeffQ, coeff_A2 q hq hpq]
      exact cf2_nonneg q k h1

end Swarm
