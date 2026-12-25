import FormalConjectures.ErdosProblems.«820»

open Filter

namespace Swarm
open Erdos820

/-- The primes `p` with `p - 1 ∣ n`, for `n ≥ 1` (all such primes are `≤ n + 1`). -/
def Pset (n : ℕ) : Finset ℕ := (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n)

lemma prod_primes_dvd_nat' {S : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ m) : ∏ p ∈ S, p ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp_prime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr (fun h => hps (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p s))
      (ih hs_prime (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

lemma dvd_pow_sub_one_of_not_dvd {p k n : ℕ} (hp : p.Prime) (hpn : (p - 1) ∣ n) (hk : 1 ≤ k)
    (hpk : ¬ p ∣ k) : p ∣ k ^ n - 1 := by
  haveI := Fact.mk hp
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨m, rfl⟩ := hpn
  have h1 : (k : ZMod p) ^ ((p - 1) * m) = 1 := by
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow]
  have hle : 1 ≤ k ^ ((p - 1) * m) := Nat.one_le_pow _ _ hk
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, h1, Nat.cast_one, sub_self]

lemma prime_dvd_mul {p k l n : ℕ} (hp : p.Prime) (hpn : (p - 1) ∣ n) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc : Nat.Coprime (k ^ n - 1) (l ^ n - 1)) : p ∣ k * l := by
  by_contra h
  rw [Nat.Prime.dvd_mul hp, not_or] at h
  have h1 := dvd_pow_sub_one_of_not_dvd hp hpn hk h.1
  have h2 := dvd_pow_sub_one_of_not_dvd hp hpn hl h.2
  have := Nat.dvd_gcd h1 h2
  rw [hc] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma two_pow_card_lt {n : ℕ} (hn : 1 ≤ n) : 2 ^ (Pset n).card < H n ^ 2 := by
  obtain ⟨k, hk2, hkH, hc⟩ := H_spec hn
  have hdvd : ∏ p ∈ Pset n, p ∣ k * H n := by
    apply prod_primes_dvd_nat'
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
    · intro p hp
      obtain ⟨-, hpp, hpn⟩ := Finset.mem_filter.mp hp
      exact prime_dvd_mul hpp hpn (by omega) (by omega) hc
  have hpos : 0 < k * H n := Nat.mul_pos (by omega) (by omega)
  have h1 : 2 ^ (Pset n).card ≤ ∏ p ∈ Pset n, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Finset.mem_filter.mp hp).2.1.two_le)
  have h2 := Nat.le_of_dvd hpos hdvd
  have h3 : k * H n < H n * H n := Nat.mul_lt_mul_of_pos_right hkH (by omega)
  rw [sq]; omega

lemma card_log_lt {n : ℕ} (hn : 1 ≤ n) :
    ((Pset n).card : ℝ) * Real.log 2 < 2 * Real.log (H n : ℝ) := by
  have h := two_pow_card_lt hn
  have hH : (0 : ℝ) < (H n : ℝ) := by
    have : 0 < H n := by
      obtain ⟨k, hk2, hkH, -⟩ := H_spec hn; omega
    exact_mod_cast this
  have h' : (2 : ℝ) ^ (Pset n).card < (H n : ℝ) ^ 2 := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at this

lemma loglog_pos' {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (Real.log (n : ℝ)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 1 < n := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  have h1 : 1 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  exact Real.log_pos h1

/-- Eventually `n ^ (c / log log n) ≥ 9`. -/
lemma eventually_rpow_ge_nine {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (9 : ℝ) ≤ (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (36 / c ^ 2 + 1)),
    eventually_ge_atTop 3] with n hL hn3
  set L := Real.log (n : ℝ) with hLdef
  have hLL := loglog_pos' hn3
  have hnpos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hc2 : 0 < 36 / c ^ 2 := by positivity
  have hLpos : 0 < L := by linarith
  set s := Real.sqrt L with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hLpos
  have hss : s * s = L := Real.mul_self_sqrt hLpos.le
  have hLLs : Real.log L < 2 * s := by
    have h1 := Real.log_le_sub_one_of_pos hspos
    rw [hs, Real.log_sqrt hLpos.le] at h1
    linarith
  have hcs : 6 ≤ c * s := by
    have h36 : 36 ≤ c ^ 2 * L := by
      have := mul_le_mul_of_nonneg_left hL (sq_nonneg c)
      have e : c ^ 2 * (36 / c ^ 2 + 1) = 36 + c ^ 2 := by field_simp
      nlinarith [sq_nonneg c]
    have hcs0 : 0 < c * s := mul_pos hc hspos
    nlinarith [hss]
  have hexp3 : (3 : ℝ) ≤ c / Real.log L * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLL]
    nlinarith
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h27 ⊢
    linarith
  rw [Real.rpow_def_of_pos hnpos]
  calc (9 : ℝ) ≤ Real.exp 3 := h9
    _ ≤ Real.exp (L * (c / Real.log L)) := Real.exp_le_exp.mpr (by linarith [mul_comm L (c / Real.log L)])

/-- From the Adleman–Pomerance–Rumely type bound to the lower half of the target. -/
theorem lower_of_APR
    (hAPR : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ))) < ((Pset n).card : ℝ)) :
    ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := by
  obtain ⟨c, hc, h⟩ := hAPR
  refine ⟨c / 2, by positivity, ?_⟩
  refine (h.and_eventually ((eventually_rpow_ge_nine hc).and (eventually_ge_atTop 3))).mono ?_
  rintro n ⟨hX, h9, hn3⟩
  have hnpos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  set Y := (n : ℝ) ^ (c / 2 / Real.log (Real.log (n : ℝ))) with hY
  have hYY : Y * Y = (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ))) := by
    rw [hY, ← Real.rpow_add hnpos]; congr 1; ring
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hnpos _
  have hY3 : 3 ≤ Y := by nlinarith
  have hcl := card_log_lt (show 1 ≤ n by omega)
  have hl2 := Real.log_two_gt_d9
  have hHpos : (0 : ℝ) < (H n : ℝ) := by
    have : 0 < H n := by
      obtain ⟨k, hk2, hkH, -⟩ := H_spec (show 1 ≤ n by omega); omega
    exact_mod_cast this
  have hYlog : Y < Real.log (H n : ℝ) := by
    have h1 : Y * Y * Real.log 2 < ((Pset n).card : ℝ) * Real.log 2 := by
      rw [hYY]; exact mul_lt_mul_of_pos_right hX (by linarith)
    nlinarith
  rwa [Real.lt_log_iff_exp_lt hHpos] at hYlog

end Swarm
