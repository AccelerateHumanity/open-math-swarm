import Mathlib

namespace Swarm

/-- The `(a,-1)`-Fibonacci sequence: `U 0 = 0`, `U 1 = 1`, `U (n+2) = a * U (n+1) - U n`. -/
def U (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a * U a (n + 1) - U a n

/-- The Pisano period `π(m)`: the least `p > 0` with `U (n+p) ≡ U n (mod m)` for all `n`. -/
noncomputable def period (a : ℤ) (m : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∀ n : ℕ, (m : ℤ) ∣ U a (n + p) - U a n}

/-- The order `ω(m)`: the number of zeros modulo `m` in one period, i.e. the number of
`n` with `0 ≤ n < π(m)` and `m ∣ U n`. -/
noncomputable def order (a : ℤ) (m : ℕ) : ℕ :=
  ((Finset.range (period a m)).filter (fun n => (m : ℤ) ∣ U a n)).card

/-- Table 8 of the paper for the parameter `a` and the moduli `m, n`: the order of `lcm(m,n)`
is `1` if `ω(m) = ω(n) = 1`, and it is `2` in the three other cases. -/
def Table (a : ℤ) (m n : ℕ) : Prop :=
  (order a m = 1 → order a n = 1 → order a (Nat.lcm m n) = 1) ∧
  (order a m = 1 → order a n = 2 → order a (Nat.lcm m n) = 2) ∧
  (order a m = 2 → order a n = 1 → order a (Nat.lcm m n) = 2) ∧
  (order a m = 2 → order a n = 2 → order a (Nat.lcm m n) = 2)

/-- Conjecture 5.2 of B. Benfield and O. Lippard, "Connecting Zeros in Pisano Periods to Prime
Factors of K-Fibonacci Numbers" (arXiv:2407.20048), as printed, without restriction on `a`:
for every `(a,-1)`-Fibonacci sequence and all integers `m, n > 1`, Table 8 gives the order
of `lcm(m,n)` in terms of the orders of `m` and `n`. -/
def Statement : Prop :=
  ∀ a : ℤ, ∀ m n : ℕ, 1 < m → 1 < n → Table a m n

lemma U_zero (a : ℤ) : U a 0 = 0 := by simp [U]
lemma U_one (a : ℤ) : U a 1 = 1 := by simp [U]
lemma U_two (a : ℤ) (n : ℕ) : U a (n + 2) = a * U a (n + 1) - U a n := by
  rw [U]

lemma U_add (a : ℤ) (k n : ℕ) :
    U a (n + k) = U a n * U a (k + 1) + U a (n + 1) * U a k - a * U a n * U a k ∧
    U a (n + k + 1) = U a (n + 1) * U a (k + 1) - U a n * U a k := by
  induction k with
  | zero => simp [U_zero, U_one]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : U a (n + (k + 1)) = U a (n + k + 1) := rfl
    have e2 : U a (n + (k + 1) + 1) = a * U a (n + k + 1) - U a (n + k) := U_two a (n + k)
    have e3 : U a (k + 1 + 1) = a * U a (k + 1) - U a k := U_two a k
    constructor
    · rw [e1, h2, e3]; ring
    · rw [e2, h1, h2, e3]; ring

lemma U_inv (a : ℤ) (n : ℕ) :
    U a (n + 1) ^ 2 - a * U a (n + 1) * U a n + U a n ^ 2 = 1 := by
  induction n with
  | zero => simp [U_zero, U_one]
  | succ n ih =>
    have e : U a (n + 1 + 1) = a * U a (n + 1) - U a n := U_two a n
    rw [e]; linarith [ih]

/-- The shift map on pairs of consecutive terms modulo `m`. -/
def shift (a : ℤ) (m : ℕ) (x : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (x.2, (a : ZMod m) * x.2 - x.1)

lemma shift_iter (a : ℤ) (m n : ℕ) :
    (shift a m)^[n] (0, 1) = ((U a n : ZMod m), (U a (n + 1) : ZMod m)) := by
  induction n with
  | zero => simp [U_zero, U_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, U_two a n]
    simp [shift]

lemma shift_inj (a : ℤ) (m : ℕ) : Function.Injective (shift a m) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  simpa using h2

lemma zmod_iff (m : ℕ) (x y : ℤ) : (x : ZMod m) = (y : ZMod m) ↔ (m : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma isPer_iff (a : ℤ) (m p : ℕ) :
    Function.IsPeriodicPt (shift a m) p (0, 1) ↔
      (m : ℤ) ∣ U a p ∧ (m : ℤ) ∣ U a (p + 1) - 1 := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, shift_iter, Prod.mk.injEq]
  have h1 := zmod_iff m (U a p) 0
  have h2 := zmod_iff m (U a (p + 1)) 1
  simp only [Int.cast_zero, Int.cast_one, sub_zero] at h1 h2
  rw [h1, h2]

lemma all_iff (a : ℤ) (m p : ℕ) :
    (∀ n : ℕ, (m : ℤ) ∣ U a (n + p) - U a n) ↔
      Function.IsPeriodicPt (shift a m) p (0, 1) := by
  rw [isPer_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [U_zero, zero_add, sub_zero] at h0
    rw [U_one, add_comm 1 p] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ n
    rw [(U_add a p n).1]
    refine ⟨U a n * d + U a (n + 1) * c - a * U a n * c, ?_⟩
    linear_combination U a n * hd + (U a (n + 1) - a * U a n) * hc

lemma period_eq (a : ℤ) (m : ℕ) (hm : 1 < m) :
    0 < period a m ∧ period a m = Function.minimalPeriod (shift a m) (0, 1) := by
  have : NeZero m := ⟨by omega⟩
  have hper : (0, 1) ∈ Function.periodicPts (shift a m) :=
    (shift_inj a m).mem_periodicPts _
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hmem : Function.minimalPeriod (shift a m) (0, 1) ∈
      {p : ℕ | 0 < p ∧ ∀ n : ℕ, (m : ℤ) ∣ U a (n + p) - U a n} :=
    ⟨hpos, (all_iff a m _).2 (Function.isPeriodicPt_minimalPeriod _ _)⟩
  have hs := Nat.sInf_mem ⟨_, hmem⟩
  refine ⟨hs.1, le_antisymm (Nat.sInf_le hmem) ?_⟩
  exact Function.IsPeriodicPt.minimalPeriod_le hs.1 ((all_iff a m _).1 hs.2)

lemma period_dvd_iff (a : ℤ) (m p : ℕ) (hm : 1 < m) :
    period a m ∣ p ↔ (m : ℤ) ∣ U a p ∧ (m : ℤ) ∣ U a (p + 1) - 1 := by
  rw [(period_eq a m hm).2, ← isPer_iff, Function.isPeriodicPt_iff_minimalPeriod_dvd]

/-- A zero at `z` forces `2z` to be a period. -/
lemma dvd_two_mul (a : ℤ) (m z : ℕ) (hm : 1 < m) (h : (m : ℤ) ∣ U a z) :
    period a m ∣ 2 * z := by
  rw [period_dvd_iff a m _ hm, two_mul, (U_add a z z).1, (U_add a z z).2]
  obtain ⟨c, hc⟩ := h
  constructor
  · exact ⟨c * (2 * U a (z + 1) - a * U a z), by
      linear_combination (2 * U a (z + 1) - a * U a z) * hc⟩
  · exact ⟨c * (a * U a (z + 1) - 2 * U a z), by
      linear_combination (a * U a (z + 1) - 2 * U a z) * hc + U_inv a z⟩

lemma order_two (a : ℤ) (m k : ℕ) (hm : 1 < m) (hk : period a m = 2 * k)
    (h : (m : ℤ) ∣ U a k) : order a m = 2 := by
  have hpos := (period_eq a m hm).1
  have : (Finset.range (period a m)).filter (fun n => (m : ℤ) ∣ U a n) = {0, k} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hd⟩
      obtain ⟨c, hc⟩ := dvd_two_mul a m z hm hd
      have hc2 : c < 2 := by
        by_contra hcon
        have : period a m * 2 ≤ period a m * c := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases c <;> omega
    · rintro (rfl | rfl)
      · exact ⟨hpos, by simp [U_zero]⟩
      · exact ⟨by omega, h⟩
  rw [order, this, Finset.card_pair (by omega)]

lemma order_one (a : ℤ) (m : ℕ) (hm : 1 < m)
    (h : ∀ k, period a m = 2 * k → ¬ (m : ℤ) ∣ U a k) : order a m = 1 := by
  have hpos := (period_eq a m hm).1
  have : (Finset.range (period a m)).filter (fun n => (m : ℤ) ∣ U a n) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hd⟩
      obtain ⟨c, hc⟩ := dvd_two_mul a m z hm hd
      have hc2 : c < 2 := by
        by_contra hcon
        have : period a m * 2 ≤ period a m * c := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases c
      · omega
      · exact absurd hd (h z (by omega))
    · rintro rfl
      exact ⟨hpos, by simp [U_zero]⟩
  rw [order, this, Finset.card_singleton]

/-- The order is always `1` or `2`, so Table 8 covers all cases. -/
theorem order_one_or_two (a : ℤ) (m : ℕ) (hm : 1 < m) : order a m = 1 ∨ order a m = 2 := by
  by_cases h : ∃ k, period a m = 2 * k ∧ (m : ℤ) ∣ U a k
  · obtain ⟨k, hk, hd⟩ := h
    exact Or.inr (order_two a m k hm hk hd)
  · push Not at h
    exact Or.inl (order_one a m hm h)

/-- If `a` or `m` is odd, the order is `1` exactly when the period is odd. -/
theorem order_one_iff (a : ℤ) (m : ℕ) (hm : 1 < m) (ho : Odd a ∨ Odd m) :
    order a m = 1 ↔ Odd (period a m) := by
  constructor
  · intro h
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨k, hk⟩ := hne
    have hk2 : period a m = 2 * k := by omega
    have hp := (period_dvd_iff a m (k + k) hm).1 (by rw [hk])
    rw [(U_add a k k).1, (U_add a k k).2] at hp
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hp
    have hi := U_inv a k
    have h2 : (m : ℤ) ∣ 2 * U a k := by
      refine ⟨U a (k + 1) * c - U a k * d, ?_⟩
      linear_combination U a (k + 1) * hc - U a k * hd - U a k * hi
    have h3 : (m : ℤ) ∣ a * U a k := by
      refine ⟨U a k * c + U a (k + 1) * d - a * U a k * d, ?_⟩
      linear_combination U a k * hc + (U a (k + 1) - a * U a k) * hd - U a (k + 1) * hi
    have h4 : (m : ℤ) ∣ U a k := by
      rcases ho with ⟨t, ht⟩ | ⟨t, ht⟩
      · have := dvd_sub h3 (h2.mul_left t)
        have e : a * U a k - t * (2 * U a k) = U a k := by rw [ht]; ring
        rwa [e] at this
      · have := dvd_sub (dvd_mul_right (m : ℤ) (U a k)) (h2.mul_left (t : ℤ))
        have e : (m : ℤ) * U a k - t * (2 * U a k) = U a k := by rw [ht]; push_cast; ring
        rwa [e] at this
    have := order_two a m k hm hk2 h4
    omega
  · intro h
    apply order_one a m hm
    intro k hk
    rw [hk] at h
    exact absurd h (by simp)

lemma one_lt_lcm {m n : ℕ} (hm : 1 < m) (hn : 1 < n) : 1 < Nat.lcm m n :=
  lt_of_lt_of_le hm (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left m n))

lemma cast_lcm_dvd (m n : ℕ) (x : ℤ) :
    ((Nat.lcm m n : ℕ) : ℤ) ∣ x ↔ (m : ℤ) ∣ x ∧ (n : ℤ) ∣ x := by
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- `π(lcm(m,n))` divides `p` iff `π(m)` and `π(n)` do. -/
lemma period_lcm (a : ℤ) (m n p : ℕ) (hm : 1 < m) (hn : 1 < n) :
    period a (Nat.lcm m n) ∣ p ↔ period a m ∣ p ∧ period a n ∣ p := by
  rw [period_dvd_iff a _ p (one_lt_lcm hm hn), period_dvd_iff a m p hm, period_dvd_iff a n p hn,
    cast_lcm_dvd, cast_lcm_dvd]
  tauto

/-- Positive part: Table 8 holds under the hypotheses of Theorem 4.27 of the paper, that is, if
`a` is odd, or if `m` and `n` are both odd. -/
theorem table_of_odd (a : ℤ) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (ho : Odd a ∨ (Odd m ∧ Odd n)) : Table a m n := by
  have hL := one_lt_lcm hm hn
  have em := order_one_iff a m hm (ho.imp id And.left)
  have en := order_one_iff a n hn (ho.imp id And.right)
  have eL := order_one_iff a (Nat.lcm m n) hL
    (ho.imp id fun h => (h.1.mul h.2).of_dvd_nat (Nat.lcm_dvd_mul m n))
  have key : Odd (period a (Nat.lcm m n)) ↔ Odd (period a m) ∧ Odd (period a n) := by
    constructor
    · intro h
      have := (period_lcm a m n _ hm hn).1 dvd_rfl
      exact ⟨h.of_dvd_nat this.1, h.of_dvd_nat this.2⟩
    · rintro ⟨h1, h2⟩
      exact (h1.mul h2).of_dvd_nat
        ((period_lcm a m n _ hm hn).2 ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩)
  rw [← em, ← en, ← eL] at key
  have hor := order_one_or_two a (Nat.lcm m n) hL
  refine ⟨fun h1 h2 => key.2 ⟨h1, h2⟩, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
  · rcases hor with h | h
    · have := key.1 h
      omega
    · exact h

lemma U_vals (a : ℤ) : U a 2 = a ∧ U a 3 = a ^ 2 - 1 ∧ U a 4 = a ^ 3 - 2 * a ∧
    U a 5 = a ^ 4 - 3 * a ^ 2 + 1 ∧ U a 6 = a ^ 5 - 4 * a ^ 3 + 3 * a ∧
    U a 7 = a ^ 6 - 5 * a ^ 4 + 6 * a ^ 2 - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [U] <;> ring

/-- For even `a` other than `0` and `2`, the moduli `2` and `|a-1|` violate Table 8:
their orders are `1` and `2`, while their least common multiple has order `1`. -/
theorem counterexample (a : ℤ) (ha : Even a) (h0 : a ≠ 0) (h2 : a ≠ 2) :
    1 < (a - 1).natAbs ∧ order a 2 = 1 ∧ order a (a - 1).natAbs = 2 ∧
      order a (Nat.lcm 2 (a - 1).natAbs) = 1 := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨v2, v3, v4, v5, v6, v7⟩ := U_vals a
  have hn : 2 < (a - 1).natAbs := by omega
  have hn1 : 1 < (a - 1).natAbs := by omega
  have hcast : ∀ x : ℤ, (((a - 1).natAbs : ℕ) : ℤ) ∣ x ↔ (a - 1) ∣ x := fun x =>
    Int.natAbs_dvd
  have hsmall : ∀ x : ℤ, (a - 1) ∣ x → x.natAbs ≤ 2 → x = 0 := by
    intro x hx hle
    by_contra hne
    have := Int.natAbs_le_of_dvd_ne_zero hx hne
    omega
  have p2 : period a 2 ∣ 2 := by
    rw [period_dvd_iff a 2 2 (by norm_num)]
    norm_num only [v2, v3]
    refine ⟨⟨b, by omega⟩, ⟨2 * b ^ 2 - 1, by rw [hb]; ring⟩⟩
  have pn : period a (a - 1).natAbs ∣ 6 := by
    rw [period_dvd_iff a _ 6 hn1, hcast, hcast]
    norm_num only [v6, v7]
    exact ⟨⟨a * (a + 1) * (a ^ 2 - 3), by ring⟩,
      ⟨(a + 1) * (a ^ 4 - 4 * a ^ 2 + 2), by ring⟩⟩
  have oddU : ∀ k, k ∣ 3 → ¬ (2 : ℤ) ∣ U a k := by
    intro k hk
    rcases (Nat.dvd_prime Nat.prime_three).1 hk with rfl | rfl
    · rw [U_one]; norm_num
    · rw [v3]
      rintro ⟨c, hc⟩
      have : 2 * (c - 2 * b ^ 2 + 1) = 1 := by rw [hb] at hc; linarith
      omega
  refine ⟨hn1, ?_, ?_, ?_⟩
  · apply order_one a 2 (by norm_num)
    intro k hk
    have : 2 * k ∣ 2 * 1 := by rw [← hk]; simpa using p2
    exact_mod_cast oddU k
      ((Nat.dvd_of_mul_dvd_mul_left (by norm_num) this).trans (one_dvd 3))
  · have hodd : ¬ period a (a - 1).natAbs ∣ 3 := by
      rw [period_dvd_iff a _ 3 hn1, hcast, hcast]
      norm_num only [v4]
      rintro ⟨-, h⟩
      have h' : (a - 1) ∣ (-2 : ℤ) := by
        have := dvd_sub h (⟨a ^ 2 + a - 1, by ring⟩ : (a - 1) ∣ a ^ 3 - 2 * a + 1)
        have e : a ^ 3 - 2 * a - 1 - (a ^ 3 - 2 * a + 1) = -2 := by ring
        rwa [e] at this
      have := hsmall _ h' (by norm_num)
      norm_num at this
    have htwo : ¬ period a (a - 1).natAbs ∣ 2 := by
      rw [period_dvd_iff a _ 2 hn1, hcast, hcast]
      norm_num only [v2]
      rintro ⟨h, -⟩
      have := hsmall 1 (by simpa using dvd_sub h (dvd_refl (a - 1))) (by norm_num)
      norm_num at this
    have h6 : period a (a - 1).natAbs = 2 * 3 := by
      have hle := Nat.le_of_dvd (by norm_num) pn
      generalize period a (a - 1).natAbs = q at *
      interval_cases q <;> revert pn hodd htwo <;> decide
    apply order_two a _ 3 hn1 h6
    rw [hcast, v3]
    exact ⟨a + 1, by ring⟩
  · have hL := one_lt_lcm (m := 2) (by norm_num) hn1
    apply order_one a _ hL
    intro k hk hd
    have : 2 * k ∣ 2 * 3 := by
      rw [← hk]
      exact (period_lcm a 2 _ 6 (by norm_num) hn1).2 ⟨p2.trans (by norm_num), pn⟩
    have hk3 := Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
    exact oddU k hk3 (by exact_mod_cast ((cast_lcm_dvd 2 _ _).1 hd).1)

lemma U_a2 (n : ℕ) : U 2 n = n ∧ U 2 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [U_zero, U_one]
  | succ n ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [U_two, ih.1, ih.2]; push_cast; ring

/-- For `a = 2` every order is `1`. -/
lemma order_a2 (m : ℕ) (hm : 1 < m) : order 2 m = 1 := by
  apply order_one 2 m hm
  intro k hk hd
  have hpos := (period_eq 2 m hm).1
  have : period 2 m ∣ k := by
    rw [period_dvd_iff 2 m k hm]
    refine ⟨hd, ?_⟩
    rw [(U_a2 k).1] at hd
    rw [(U_a2 k).2]
    simpa using hd
  have := Nat.le_of_dvd (by omega) this
  omega

/-- For `a = 0` the order is `1` for `m = 2` and `2` for `m > 2`. -/
lemma order_a0 (m : ℕ) (hm : 1 < m) : order 0 m = if m = 2 then 1 else 2 := by
  obtain ⟨v2, v3, v4, v5, -, -⟩ := U_vals 0
  split_ifs with h
  · subst h
    apply order_one 0 2 hm
    intro k hk
    have p2 : period 0 2 ∣ 2 := by
      rw [period_dvd_iff 0 2 2 hm]
      norm_num [v2, v3]
    have : 2 * k ∣ 2 * 1 := by rw [← hk]; simpa using p2
    have hk1 := Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) this)
    rw [hk1, U_one]; norm_num
  · have p4 : period 0 m ∣ 4 := by
      rw [period_dvd_iff 0 m 4 hm]
      norm_num [v4, v5]
    have p2 : ¬ period 0 m ∣ 2 := by
      rw [period_dvd_iff 0 m 2 hm]
      norm_num only [v3]
      rintro ⟨-, h'⟩
      have h3 : m ∣ 2 := by
        have := Int.natAbs_dvd_natAbs.2 h'
        simpa using this
      have := Nat.le_of_dvd (by norm_num) h3
      omega
    have h4 : period 0 m = 2 * 2 := by
      have hle := Nat.le_of_dvd (by norm_num) p4
      generalize period 0 m = q at *
      interval_cases q <;> revert p4 p2 <;> decide
    exact order_two 0 m 2 hm h4 (by rw [v2]; exact dvd_zero _)

/-- Complete answer: Table 8 is valid for all moduli `m, n > 1` if and only if
`a` is odd or `a = 0` or `a = 2`. -/
theorem table_iff (a : ℤ) :
    (∀ m n : ℕ, 1 < m → 1 < n → Table a m n) ↔ (Odd a ∨ a = 0 ∨ a = 2) := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨c1, c2, c3, c4⟩ := counterexample a h1 h2 h3
    have := (h 2 _ (by norm_num) c1).2.1 c2 c3
    omega
  · rintro (h | rfl | rfl) m n hm hn
    · exact table_of_odd a m n hm hn (Or.inl h)
    · have hL := one_lt_lcm hm hn
      have d1 := Nat.le_of_dvd (by omega) (Nat.dvd_lcm_left m n)
      have d2 := Nat.le_of_dvd (by omega) (Nat.dvd_lcm_right m n)
      unfold Table
      rw [order_a0 m hm, order_a0 n hn, order_a0 _ hL]
      by_cases e1 : m = 2 <;> by_cases e2 : n = 2
      · subst e1; subst e2; simp
      · have : Nat.lcm m n ≠ 2 := by omega
        rw [if_neg this]; simp [e1, e2]
      · have : Nat.lcm m n ≠ 2 := by omega
        rw [if_neg this]; simp [e1, e2]
      · have : Nat.lcm m n ≠ 2 := by omega
        rw [if_neg this]; simp [e1, e2]
    · unfold Table
      rw [order_a2 m hm, order_a2 n hn, order_a2 _ (one_lt_lcm hm hn)]
      simp

/-- Conjecture 5.2 as printed is false; for instance `a = 4`, `m = 2`, `n = 3`. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨c1, c2, c3, c4⟩ := counterexample 4 (by decide) (by norm_num) (by norm_num)
  have := (h 4 2 _ (by norm_num) c1).2.1 c2 c3
  omega


/-- Both readings of Conjecture 5.2 (suggested by the meaning review). -/
def StatementBoth : Prop :=
  (∀ a : ℤ, ∀ m n : ℕ, 1 < m → 1 < n → (Odd a ∨ (Odd m ∧ Odd n)) → Table a m n) ∧
  (∀ a : ℤ, (∀ m n : ℕ, 1 < m → 1 < n → Table a m n) ↔ (Odd a ∨ a = 0 ∨ a = 2))

theorem solution_both : StatementBoth := ⟨table_of_odd, table_iff⟩

#print axioms solution_both
#print axioms order_one_or_two
#print axioms solution

end Swarm
