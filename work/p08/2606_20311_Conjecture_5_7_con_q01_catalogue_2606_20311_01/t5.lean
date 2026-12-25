import Mathlib
namespace Swarm
def Hf (p n : ℕ) : ℤ := p * ((n / (p*p) : ℕ) : ℤ) + min (((n % (p*p) : ℕ) : ℤ) + 1) p
def cf (p q k : ℕ) : ℤ :=
  Hf p k - 2 * (if q ≤ k then Hf p (k - q) else 0) + (if 2 * q ≤ k then Hf p (k - 2 * q) else 0)
def cf2 (q k : ℕ) : ℤ :=
  Hf 2 k - 2 * (if q ≤ k then Hf 2 (k - q) else 0) + 2 * (if 2 * q ≤ k then Hf 2 (k - 2 * q) else 0)
   - 2 * (if 3 * q ≤ k then Hf 2 (k - 3 * q) else 0) + (if 4 * q ≤ k then Hf 2 (k - 4 * q) else 0)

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
  have hm1 : 1 ≤ m := by omega
  have hq2 := hq.two_le
  have hp0 : 0 < p := by omega
  have hPp : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hqp : 3 * q ≤ q * p := by rw [mul_comm]; exact Nat.mul_le_mul_right q hp3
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
    by_cases hm1' : m = 1
    · subst hm1'
      have hp3' : p = 3 := by omega
      subst hp3'
      have hq8 : q ≠ 8 := by rintro rfl; norm_num at hq
      omega
    · have hm2 : 2 ≤ m := by omega
      subst hm
      have : 2 * q ≤ q * m := by rw [mul_comm]; exact Nat.mul_le_mul_right q hm2
      nlinarith
  set P := p * p with hP
  have hPpos : 0 < P := Nat.mul_pos hp0 hp0
  set a := q / P
  set t := q % P
  have hqat : q = P * a + t := (Nat.div_add_mod q P).symm
  have htP : t < P := Nat.mod_lt q hPpos
  have ht0 : t ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := Dvd.dvd.trans (dvd_mul_right p p) (Nat.dvd_of_mod_eq_zero h0)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd)
  have hpa : ((P * a : ℕ) : ℤ) = (p:ℤ) * ((p * a : ℕ) : ℤ) := by push_cast [hP]; ring
  by_cases h1 : t < p
  · refine ⟨q + P * a + (p - 1), by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega),
      H_eq p (2 * a) (t + (p - 1)) _ hp0 (by rw [hqat]; ring_nf; omega) (by omega),
      H_eq p a (p - 1) _ hp0 (by omega) (by omega),
      H_small p _ hp0 (show q + P * a + (p - 1) - 2 * q < P by omega)]
    push_cast [show 1 ≤ p by omega, show q ≤ q + P * a + (p - 1) by omega,
      show 2 * q ≤ q + P * a + (p - 1) by omega]
    omega
  by_cases h3 : t + (p - 1) < P
  · refine ⟨q + P * (a + 1) + (p - 1), by omega, ?_⟩
    unfold cf
    rw [if_pos (by omega), if_pos (by omega),
      H_eq p (2 * a + 1) (t + (p - 1)) _ hp0 (by rw [hqat]; ring_nf; omega) (by omega),
      H_eq p (a + 1) (p - 1) _ hp0 (by omega) (by omega),
      H_small p _ hp0 (show q + P * (a + 1) + (p - 1) - 2 * q < P by rw [hqat]; ring_nf; omega)]
    sorry
  · sorry

end Swarm
