import FormalConjectures.OEIS.«92243»

/-!
# A092243: the tug-of-war score is positive again after stage 250000

With `p 0 = 2, p 1 = 3, …` the primes, the score at stage `n = 261150` (where `p n = 3666581`)
is `a n = 1 > 0`.

The proof is a computation checked by the kernel alone.  Finite sets of natural numbers are coded
as natural numbers through their binary digits, so that whole sets are processed with a few
thousand operations on numbers of about 3.7 million bits.

* `sieve` is a bit-parallel sieve of Eratosthenes.
* `Uset` codes a set of primes `q` whose next gap is larger than the previous gap, and `Dset` codes
  a set containing all primes `q` whose next gap is smaller than the previous gap.
* `popc` counts the elements of a coded set.
-/

namespace Swarm

open Finset

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

theorem bfalse {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-! ### Bit sets: `x : ℕ` codes the finite set of all `i` with `x.testBit i` -/

/-- Set difference of two bit sets. -/
def diff (a b : ℕ) : ℕ := (a ||| b) ^^^ b

theorem diff_iff (a b i : ℕ) :
    (diff a b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = false := by
  rw [diff, Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- Union of the bit sets `f q` for `lo ≤ q < lo + 2 ^ k`, by binary splitting. -/
def orRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | k + 1, lo => orRange f k lo ||| orRange f k (lo + 2 ^ k)

theorem testBit_orRange (f : ℕ → ℕ) (i : ℕ) : ∀ k lo : ℕ,
    (orRange f k lo).testBit i = true ↔
      ∃ q, lo ≤ q ∧ q < lo + 2 ^ k ∧ (f q).testBit i = true := by
  intro k
  induction k with
  | zero =>
    intro lo
    constructor
    · intro h
      exact ⟨lo, le_refl _, by simp, h⟩
    · rintro ⟨q, h1, h2, h3⟩
      have h5 : q < lo + 1 := by simpa using h2
      have h4 : q = lo := by omega
      rw [h4] at h3
      exact h3
  | succ k ih =>
    intro lo
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ]
      omega
    rw [orRange, Nat.testBit_or, Bool.or_eq_true, ih, ih, hp]
    constructor
    · rintro (⟨q, h1, h2, h3⟩ | ⟨q, h1, h2, h3⟩)
      · exact ⟨q, h1, by omega, h3⟩
      · exact ⟨q, by omega, by omega, h3⟩
    · rintro ⟨q, h1, h2, h3⟩
      by_cases h : q < lo + 2 ^ k
      · exact Or.inl ⟨q, h1, h, h3⟩
      · exact Or.inr ⟨q, by omega, by omega, h3⟩

/-- The bit set `{0, q, 2 q, …, (J - 1) q}`. -/
def mult (q J : ℕ) : ℕ := (2 ^ (q * J) - 1) / (2 ^ q - 1)

theorem testBit_geom (q : ℕ) (hq : 1 ≤ q) : ∀ J i : ℕ,
    (∑ k ∈ range J, (2 ^ q) ^ k : ℕ).testBit i = true ↔ q ∣ i ∧ i < q * J := by
  intro J
  induction J with
  | zero =>
    intro i
    simp
  | succ J ih =>
    intro i
    have e : (∑ k ∈ range (J + 1), (2 ^ q) ^ k : ℕ)
        = 2 ^ q * (∑ k ∈ range J, (2 ^ q) ^ k) + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ, mul_comm]
    have h1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
    rw [e, Nat.testBit_two_pow_mul_add _ h1]
    by_cases h : i < q
    · rw [ite_eq_left h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h0
        subst h0
        exact ⟨dvd_zero _, by positivity⟩
      · rintro ⟨h2, _⟩
        exact Nat.eq_zero_of_dvd_of_lt h2 h
    · rw [ite_eq_right h, ih]
      obtain ⟨c, rfl⟩ : ∃ c, i = q + c := ⟨i - q, by omega⟩
      rw [Nat.add_sub_cancel_left, Nat.mul_succ, Nat.dvd_add_right (dvd_refl q)]
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨h2, by omega⟩
      · rintro ⟨h2, h3⟩
        exact ⟨h2, by omega⟩

theorem testBit_mult (q J : ℕ) (hq : 1 ≤ q) (i : ℕ) :
    (mult q J).testBit i = true ↔ q ∣ i ∧ i < q * J := by
  have h2 : 2 ≤ 2 ^ q := by
    have h1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
    omega
  rw [← testBit_geom q hq J i, Nat.geomSum_eq h2, mult, pow_mul]

/-! ### A sieve -/

/-- For `i < N`, the bit `i` is set if `i < 2` or `i` is a proper multiple of some `q` in `B`
(with `2 ≤ q < 2 + 2 ^ k`). -/
def comps (B N k : ℕ) : ℕ :=
  orRange (fun q => if B.testBit q = true then mult q (N / q + 1) <<< (2 * q) else 0) k 2 ||| 3

/-- The primes below `N`, if `B` contains all primes up to `√N`. -/
def sieve (B N k : ℕ) : ℕ := diff (2 ^ N - 1) (comps B N k)

theorem testBit_comps (B N k : ℕ)
    (hB : ∀ q : ℕ, q.Prime → q * q < N → B.testBit q = true ∧ q < 2 + 2 ^ k)
    (i : ℕ) (hi : i < N) : (comps B N k).testBit i = true ↔ ¬ i.Prime := by
  have h3 : (3 : ℕ).testBit i = decide (i < 2) := by
    have h := Nat.testBit_two_pow_sub_one 2 i
    exact h
  rw [comps, Nat.testBit_or, Bool.or_eq_true, testBit_orRange, h3, decide_eq_true_eq]
  constructor
  · rintro (⟨q, h1, _, h⟩ | h)
    · have h' : (if B.testBit q = true then mult q (N / q + 1) <<< (2 * q) else 0).testBit i
          = true := h
      by_cases hb : B.testBit q = true
      · rw [ite_eq_left hb, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          testBit_mult q _ (by omega)] at h'
        obtain ⟨h4, h5, _⟩ := h'
        have h6 : q ∣ i := by
          have h7 : q ∣ (i - 2 * q) + 2 * q := dvd_add h5 (dvd_mul_left q 2)
          rwa [Nat.sub_add_cancel h4] at h7
        exact Nat.not_prime_of_dvd_of_lt h6 h1 (by omega)
      · rw [ite_eq_right hb, Nat.zero_testBit] at h'
        exact absurd h' (by decide)
    · intro hp
      have := hp.two_le
      omega
  · intro hp
    by_cases h2 : i < 2
    · exact Or.inr h2
    · left
      have hi1 : i ≠ 1 := by omega
      obtain ⟨q, hq, hqi, hsq⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ i ∧ q * q ≤ i :=
        ⟨i.minFac, Nat.minFac_prime hi1, Nat.minFac_dvd i, by
          rw [← sq]
          exact Nat.minFac_sq_le_self (by omega) hp⟩
      have hq2 := hq.two_le
      obtain ⟨hb, hk⟩ := hB q hq (by omega)
      refine ⟨q, hq2, hk, ?_⟩
      show (if B.testBit q = true then mult q (N / q + 1) <<< (2 * q) else 0).testBit i = true
      rw [ite_eq_left hb, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        testBit_mult q _ (by omega)]
      have h2q : 2 * q ≤ i := le_trans (Nat.mul_le_mul_right q hq2) hsq
      refine ⟨h2q, Nat.dvd_sub hqi (dvd_mul_left q 2), ?_⟩
      exact lt_of_le_of_lt (Nat.sub_le _ _)
        (lt_trans hi (Nat.lt_mul_div_succ N (by omega : 0 < q)))

theorem testBit_sieve (B N k : ℕ)
    (hB : ∀ q : ℕ, q.Prime → q * q < N → B.testBit q = true ∧ q < 2 + 2 ^ k)
    (i : ℕ) (hi : i < N) : (sieve B N k).testBit i = true ↔ i.Prime := by
  have h := testBit_comps B N k hB i hi
  rw [sieve, diff_iff, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1⟩
    by_contra h2
    rw [h.2 h2] at h1
    exact absurd h1 (by decide)
  · intro h1
    exact ⟨hi, bfalse fun h2 => h.1 h2 h1⟩

/-- The primes below 2100. -/
def P0 : ℕ := sieve (2 ^ 64 - 1) 2100 6

/-- The primes up to `T`. -/
def bigP (T : ℕ) : ℕ := sieve P0 (T + 1) 11

theorem testBit_P0 (i : ℕ) (hi : i < 2100) : P0.testBit i = true ↔ i.Prime := by
  unfold P0
  refine testBit_sieve (2 ^ 64 - 1) 2100 6 ?_ i hi
  intro q _ hq
  have h1 : q < 64 := by
    by_contra h
    have := Nat.mul_le_mul (not_lt.1 h) (not_lt.1 h)
    omega
  have h2 : (2 : ℕ) + 2 ^ 6 = 66 := by norm_num
  rw [Nat.testBit_two_pow_sub_one, h2]
  exact ⟨decide_eq_true h1, by omega⟩

theorem testBit_bigP (T : ℕ) (hT : T + 1 ≤ 4202500) (i : ℕ) (hi : i ≤ T) :
    (bigP T).testBit i = true ↔ i.Prime := by
  unfold bigP
  refine testBit_sieve P0 (T + 1) 11 ?_ i (by omega)
  intro q hq hqq
  have h1 : q < 2050 := by
    by_contra h
    have := Nat.mul_le_mul (not_lt.1 h) (not_lt.1 h)
    omega
  have h2 : (2 : ℕ) + 2 ^ 11 = 2050 := by norm_num
  rw [h2]
  exact ⟨(testBit_P0 q (by omega)).2 hq, h1⟩

/-! ### Counting the elements of a bit set -/

theorem modCount (w : ℕ) (hw : 1 ≤ w) : ∀ m y : ℕ,
    (∀ i, y.testBit i = true → w ∣ i ∧ i < w * m) →
    y ≡ ∑ j ∈ range m, (y.testBit (w * j)).toNat [MOD 2 ^ w - 1] := by
  intro m
  induction m with
  | zero =>
    intro y h
    have h0 : y = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      refine bfalse fun hne => ?_
      have h9 := (h i hne).2
      rw [Nat.mul_zero] at h9
      exact Nat.not_lt_zero _ h9
    have e0 : ∑ j ∈ range 0, (y.testBit (w * j)).toNat = y := by
      rw [Finset.sum_range_zero, h0]
    show y % (2 ^ w - 1) = (∑ j ∈ range 0, (y.testBit (w * j)).toNat) % (2 ^ w - 1)
    rw [e0]
  | succ m ih =>
    intro y h
    have hw2 : 2 ^ w * (y / 2 ^ w) + y % 2 ^ w = y := Nat.div_add_mod y (2 ^ w)
    have hlow : y % 2 ^ w = (y.testBit 0).toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_bool_toNat]
      by_cases hi0 : i = 0
      · subst hi0
        have hw' : 0 < w := hw
        simp [hw']
      · by_cases hiw : i < w
        · have h5 : y.testBit i = false := by
            refine bfalse fun hne => ?_
            exact hi0 (Nat.eq_zero_of_dvd_of_lt (h i hne).1 hiw)
          simp [h5, hi0]
        · simp [hiw, hi0]
    have hdiv : ∀ i, (y / 2 ^ w).testBit i = y.testBit (i + w) := by
      intro i
      rw [Nat.testBit_div_two_pow]
    have hih := ih (y / 2 ^ w) (by
      intro i hi
      rw [hdiv] at hi
      obtain ⟨h1, h2⟩ := h _ hi
      rw [Nat.add_comm] at h1
      refine ⟨(Nat.dvd_add_right (dvd_refl w)).1 h1, ?_⟩
      rw [Nat.mul_succ] at h2
      omega)
    have hone : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
      have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have h2 : (2 ^ w - 1) + 1 ≡ 1 [MOD 2 ^ w - 1] := Nat.add_mod_left _ _
      rwa [Nat.sub_add_cancel h1] at h2
    have h6 : 2 ^ w * (y / 2 ^ w) + (y.testBit 0).toNat
        ≡ 1 * (∑ j ∈ range m, ((y / 2 ^ w).testBit (w * j)).toNat) + (y.testBit 0).toNat
          [MOD 2 ^ w - 1] :=
      Nat.ModEq.add_right _ (Nat.ModEq.mul hone hih)
    have h7 : 1 * (∑ j ∈ range m, ((y / 2 ^ w).testBit (w * j)).toNat) + (y.testBit 0).toNat
        = ∑ j ∈ range (m + 1), (y.testBit (w * j)).toNat := by
      rw [Finset.sum_range_succ', one_mul, Nat.mul_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hdiv, Nat.mul_succ]
    rw [h7, ← hlow, hw2] at h6
    exact h6

theorem mod_eq_count (w m x r : ℕ) (hw : 1 ≤ w) (hm : m < 2 ^ w - 1) :
    ((x >>> r) &&& mult w m) % (2 ^ w - 1)
      = ∑ j ∈ range m, (x.testBit (r + w * j)).toNat := by
  have hb : ∀ i, ((x >>> r) &&& mult w m).testBit i
      = (x.testBit (r + i) && (mult w m).testBit i) := by
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have h1 := modCount w hw m ((x >>> r) &&& mult w m) (by
    intro i hi
    rw [hb, Bool.and_eq_true] at hi
    exact (testBit_mult w m hw i).1 hi.2)
  have h2 : ∑ j ∈ range m, (((x >>> r) &&& mult w m).testBit (w * j)).toNat
      = ∑ j ∈ range m, (x.testBit (r + w * j)).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    have h3 : (mult w m).testBit (w * j) = true := by
      rw [testBit_mult w m hw]
      exact ⟨dvd_mul_right w j, mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hw⟩
    rw [hb, h3, Bool.and_true]
  rw [h2] at h1
  have h4 : ∑ j ∈ range m, (x.testBit (r + w * j)).toNat ≤ m := by
    calc ∑ j ∈ range m, (x.testBit (r + w * j)).toNat
        ≤ ∑ _j ∈ range m, 1 := Finset.sum_le_sum (fun j _ => toNat_le_one _)
      _ = m := by simp
  have h5 : ((x >>> r) &&& mult w m) % (2 ^ w - 1)
      = (∑ j ∈ range m, (x.testBit (r + w * j)).toNat) % (2 ^ w - 1) := h1
  rw [h5, Nat.mod_eq_of_lt (lt_of_le_of_lt h4 hm)]

/-- Bit-parallel counting: the bits of `x` in positions `≡ r (mod w)` are counted by one
reduction modulo `2 ^ w - 1`. -/
def popc (w M x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => popc w M x r + ((x >>> r) &&& M) % (2 ^ w - 1)

theorem popc_eq (w m x : ℕ) (hw : 1 ≤ w) (hm : m < 2 ^ w - 1) : ∀ r : ℕ,
    popc w (mult w m) x r
      = ∑ s ∈ range r, ∑ j ∈ range m, (x.testBit (s + w * j)).toNat := by
  intro r
  induction r with
  | zero => rw [popc, Finset.sum_range_zero]
  | succ r ih => rw [popc, ih, mod_eq_count w m x r hw hm, Finset.sum_range_succ]

theorem sum_split (f : ℕ → ℕ) (w : ℕ) : ∀ m : ℕ,
    ∑ s ∈ range w, ∑ j ∈ range m, f (s + w * j) = ∑ i ∈ range (w * m), f i := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ s ∈ range w, ∑ j ∈ range (m + 1), f (s + w * j)
        = ∑ j ∈ range m, f (s + w * j) + f (w * m + s) := by
      intro s _
      rw [Finset.sum_range_succ, Nat.add_comm s (w * m)]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, Nat.mul_succ, Finset.sum_range_add]

theorem sum_toNat (s : Finset ℕ) (f : ℕ → Bool) :
    ∑ k ∈ s, (f k).toNat = #{k ∈ s | f k = true} := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases f i <;> rfl

theorem popc_card (w m x : ℕ) (hw : 1 ≤ w) (hm : m < 2 ^ w - 1) :
    popc w (mult w m) x w = #{i ∈ range (w * m) | x.testBit i = true} := by
  rw [popc_eq w m x hw hm w, ← sum_toNat]
  exact sum_split (fun i => (x.testBit i).toNat) w m

/-! ### Comparing the gaps on both sides of a prime -/

/-- Positions having an element of `P` at distance at most `j` to the left. -/
def Lset (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Lset P j ||| (P <<< (j + 1))

/-- Positions having an element of `P` at distance at most `j` to the right. -/
def Rset (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Rset P j ||| (P >>> (j + 1))

theorem testBit_Lset (P q : ℕ) : ∀ j : ℕ, (Lset P j).testBit q = true ↔
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ i ≤ q ∧ P.testBit (q - i) = true := by
  intro j
  induction j with
  | zero =>
    rw [Lset, Nat.zero_testBit]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨i, h1, h2, _⟩
      exfalso
      omega
  | succ j ih =>
    rw [Lset, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨i, h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨i, h1, by omega, h3, h4⟩
      · exact ⟨j + 1, by omega, le_refl _, h1, h2⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      by_cases h : i ≤ j
      · exact Or.inl ⟨i, h1, h, h3, h4⟩
      · have h5 : i = j + 1 := by omega
        rw [h5] at h3 h4
        exact Or.inr ⟨h3, h4⟩

theorem testBit_Rset (P q : ℕ) : ∀ j : ℕ, (Rset P j).testBit q = true ↔
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ P.testBit (i + q) = true := by
  intro j
  induction j with
  | zero =>
    rw [Rset, Nat.zero_testBit]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨i, h1, h2, _⟩
      exfalso
      omega
  | succ j ih =>
    rw [Rset, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftRight]
    constructor
    · rintro (⟨i, h1, h2, h3⟩ | h1)
      · exact ⟨i, h1, by omega, h3⟩
      · exact ⟨j + 1, by omega, le_refl _, h1⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases h : i ≤ j
      · exact Or.inl ⟨i, h1, h, h3⟩
      · have h5 : i = j + 1 := by omega
        rw [h5] at h3
        exact Or.inr h3

/-- Union of `A i \ B i` for `1 ≤ i ≤ j`. -/
def scan (A B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => scan A B j ||| diff (A (j + 1)) (B (j + 1))

theorem testBit_scan (A B : ℕ → ℕ) (q : ℕ) : ∀ j : ℕ, (scan A B j).testBit q = true ↔
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ (A i).testBit q = true ∧ (B i).testBit q = false := by
  intro j
  induction j with
  | zero =>
    rw [scan, Nat.zero_testBit]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨i, h1, h2, _⟩
      exfalso
      omega
  | succ j ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_true, ih, diff_iff]
    constructor
    · rintro (⟨i, h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨i, h1, by omega, h3, h4⟩
      · exact ⟨j + 1, by omega, le_refl _, h1, h2⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      by_cases h : i ≤ j
      · exact Or.inl ⟨i, h1, h, h3, h4⟩
      · have h5 : i = j + 1 := by omega
        rw [h5] at h3 h4
        exact Or.inr ⟨h3, h4⟩

/-- The elements `i` of `P` with `3 ≤ i < T`. -/
def Pmid (T P : ℕ) : ℕ := diff (2 ^ T - 1) 7 &&& P

/-- Elements of `P` in `[3, T)` whose next gap is larger than the previous gap. -/
def Uset (T P J : ℕ) : ℕ := scan (Lset P) (Rset P) J &&& Pmid T P

/-- Contains the elements of `P` in `[3, T)` whose next gap is smaller than the previous gap. -/
def Dset (T P J : ℕ) : ℕ :=
  (scan (Rset P) (Lset P) J &&& Pmid T P) ||| diff (Pmid T P) (Lset P J ||| Rset P J)

theorem testBit_Pmid (T P i : ℕ) :
    (Pmid T P).testBit i = true ↔ 3 ≤ i ∧ i < T ∧ P.testBit i = true := by
  have h7 : (7 : ℕ).testBit i = decide (i < 3) := by
    have h := Nat.testBit_two_pow_sub_one 3 i
    exact h
  rw [Pmid, Nat.testBit_and, Bool.and_eq_true, diff_iff, Nat.testBit_two_pow_sub_one, h7,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2, by omega⟩, h3⟩

theorem up_sound {T P : ℕ} (J : ℕ) (hP : ∀ i ≤ T, (P.testBit i = true ↔ i.Prime)) {x q y : ℕ}
    (hxq : x < q) (hqy : q < y) (hyT : y ≤ T) (hy : y.Prime)
    (h1 : ∀ m, x < m → m < q → ¬ m.Prime)
    (h : (Uset T P J).testBit q = true) : q - x < y - q := by
  rw [Uset, Nat.testBit_and, Bool.and_eq_true, testBit_scan] at h
  obtain ⟨⟨i, hi1, hiJ, hL, hR⟩, _⟩ := h
  rw [testBit_Lset] at hL
  obtain ⟨i', h3, h4, h5, h6⟩ := hL
  have h7 : (q - i').Prime := (hP _ (by omega)).1 h6
  have h8 : q - i' ≤ x := by
    by_contra hc
    exact h1 (q - i') (by omega) (by omega) h7
  have h9 : i < y - q := by
    by_contra hc
    have h10 : (Rset P i).testBit q = true := by
      rw [testBit_Rset]
      refine ⟨y - q, by omega, by omega, ?_⟩
      rw [Nat.sub_add_cancel hqy.le]
      exact (hP y hyT).2 hy
    rw [h10] at hR
    exact absurd hR (by decide)
  omega

theorem down_complete {T P : ℕ} (J : ℕ) (hP : ∀ i ≤ T, (P.testBit i = true ↔ i.Prime))
    {x q y : ℕ} (hq3 : 3 ≤ q) (hxq : x < q) (hqy : q < y) (hyT : y ≤ T) (hq : q.Prime)
    (hy : y.Prime) (h1 : ∀ m, x < m → m < q → ¬ m.Prime)
    (h2 : ∀ m, q < m → m < y → ¬ m.Prime)
    (h : y - q < q - x) : (Dset T P J).testBit q = true := by
  have hmid : (Pmid T P).testBit q = true :=
    (testBit_Pmid T P q).2 ⟨hq3, by omega, (hP q (by omega)).2 hq⟩
  rw [Dset, Nat.testBit_or, Bool.or_eq_true]
  by_cases hJ : y - q ≤ J
  · left
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_scan]
    refine ⟨⟨y - q, by omega, hJ, ?_, ?_⟩, hmid⟩
    · rw [testBit_Rset]
      refine ⟨y - q, by omega, le_refl _, ?_⟩
      rw [Nat.sub_add_cancel hqy.le]
      exact (hP y hyT).2 hy
    · refine bfalse fun hL => ?_
      rw [testBit_Lset] at hL
      obtain ⟨i', h3, h4, h5, h6⟩ := hL
      exact h1 (q - i') (by omega) (by omega) ((hP _ (by omega)).1 h6)
  · right
    rw [diff_iff]
    refine ⟨hmid, bfalse fun hX => ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_Lset, testBit_Rset] at hX
    rcases hX with ⟨i', h3, h4, h5, h6⟩ | ⟨i', h3, h4, h5⟩
    · exact h1 (q - i') (by omega) (by omega) ((hP _ (by omega)).1 h6)
    · exact h2 (i' + q) (by omega) (by omega) ((hP _ (by omega)).1 h5)

theorem sign_ge {T P : ℕ} (J : ℕ) (hP : ∀ i ≤ T, (P.testBit i = true ↔ i.Prime))
    {x q y : ℕ} (hq3 : 3 ≤ q) (hxq : x < q) (hqy : q < y) (hyT : y ≤ T) (hq : q.Prime)
    (hy : y.Prime) (h1 : ∀ m, x < m → m < q → ¬ m.Prime)
    (h2 : ∀ m, q < m → m < y → ¬ m.Prime) :
    (((Uset T P J).testBit q).toNat : ℤ) - (((Dset T P J).testBit q).toNat : ℤ)
      ≤ (((y - q : ℕ) : ℤ) - ((q - x : ℕ) : ℤ)).sign := by
  have hu := toNat_le_one ((Uset T P J).testBit q)
  have hd := toNat_le_one ((Dset T P J).testBit q)
  rcases lt_trichotomy (y - q) (q - x) with h | h | h
  · have hU : (Uset T P J).testBit q = false :=
      bfalse fun hc => by
        have := up_sound J hP hxq hqy hyT hy h1 hc
        omega
    have hD : (Dset T P J).testBit q = true :=
      down_complete J hP hq3 hxq hqy hyT hq hy h1 h2 h
    have hs : (((y - q : ℕ) : ℤ) - ((q - x : ℕ) : ℤ)).sign = -1 :=
      Int.sign_eq_neg_one_of_neg (by omega)
    rw [hU, hD, hs]
    decide
  · have hU : (Uset T P J).testBit q = false :=
      bfalse fun hc => by
        have := up_sound J hP hxq hqy hyT hy h1 hc
        omega
    have hs : (((y - q : ℕ) : ℤ) - ((q - x : ℕ) : ℤ)).sign = 0 := by
      rw [h, sub_self, Int.sign_zero]
    have hU' : ((Uset T P J).testBit q).toNat = 0 := by
      rw [hU]
      rfl
    rw [hs, hU']
    omega
  · have hs : (((y - q : ℕ) : ℤ) - ((q - x : ℕ) : ℤ)).sign = 1 :=
      Int.sign_eq_one_of_pos (by omega)
    rw [hs]
    omega

/-! ### The score -/

theorem not_prime_between {k m : ℕ} (h1 : Nat.nth Nat.Prime k < m)
    (h2 : m < Nat.nth Nat.Prime (k + 1)) : ¬ m.Prime := by
  intro hm
  have h3 := (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hm).2 h1
  exact absurd h2 (not_lt.2 h3)

theorem term_ge {T P : ℕ} (J : ℕ) (hP : ∀ i ≤ T, (P.testBit i = true ↔ i.Prime)) (k : ℕ)
    (hk : 2 ≤ k) (hkT : Nat.nth Nat.Prime k ≤ T) :
    (((Uset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ)
        - (((Dset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ)
      ≤ ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hxq : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) := hmono (by omega)
  have hqy : Nat.nth Nat.Prime (j + 1) < Nat.nth Nat.Prime (j + 2) := hmono (by omega)
  have hx : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
  have hx2 := hx.two_le
  have h := sign_ge J hP (x := Nat.nth Nat.Prime j) (q := Nat.nth Nat.Prime (j + 1))
    (y := Nat.nth Nat.Prime (j + 2)) (by omega) hxq hqy hkT (Nat.prime_nth_prime _)
    (Nat.prime_nth_prime _) (fun m a b => not_prime_between a b)
    (fun m a b => not_prime_between a b)
  have e1 : j + 2 - 1 = j + 1 := rfl
  have e2 : j + 1 - 1 = j := rfl
  rw [e1]
  unfold OeisA92243.primeGap
  rw [e1, e2]
  exact h

theorem score_ge {T P : ℕ} (J N : ℕ) (hT : T.Prime) (hTN : T ≤ N)
    (hP : ∀ i ≤ T, (P.testBit i = true ↔ i.Prime))
    (hn : 2 ≤ Nat.count Nat.Prime T) :
    (#{i ∈ range N | (Uset T P J).testBit i = true} : ℤ)
        - (#{i ∈ range N | (Dset T P J).testBit i = true} : ℤ)
      ≤ OeisA92243.a (Nat.count Nat.Prime T) := by
  have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime T) = T := Nat.nth_count hT
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  set n := Nat.count Nat.Prime T with hndef
  have hU : #{i ∈ range N | (Uset T P J).testBit i = true}
      ≤ ∑ k ∈ Icc 2 n, ((Uset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat := by
    rw [sum_toNat]
    have hprop : ∀ i, (Uset T P J).testBit i = true → 3 ≤ i ∧ i < T ∧ i.Prime := by
      intro i hi
      rw [Uset, Nat.testBit_and, Bool.and_eq_true, testBit_Pmid] at hi
      obtain ⟨_, h1, h2, h3⟩ := hi
      exact ⟨h1, h2, (hP i h2.le).1 h3⟩
    refine Finset.card_le_card_of_injOn (fun i => Nat.count Nat.Prime i + 1) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      obtain ⟨h1, h2, h3⟩ := hprop i hi'
      have h4 : Nat.count Nat.Prime 2 < Nat.count Nat.Prime i :=
        Nat.count_strict_mono Nat.prime_two (by omega)
      have h5 : Nat.count Nat.Prime i < n := Nat.count_strict_mono h3 h2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩)
      · show 2 ≤ Nat.count Nat.Prime i + 1
        omega
      · show Nat.count Nat.Prime i + 1 ≤ n
        omega
      · show (Uset T P J).testBit (Nat.nth Nat.Prime (Nat.count Nat.Prime i + 1 - 1)) = true
        rw [Nat.add_sub_cancel, Nat.nth_count h3]
        exact hi'
    · intro i hi i' hi' h
      have h1 := hprop i (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have h2 := hprop i' (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).2
      have h3 : Nat.count Nat.Prime i + 1 = Nat.count Nat.Prime i' + 1 := h
      exact Nat.count_injective h1.2.2 h2.2.2 (by omega)
  have hD : ∑ k ∈ Icc 2 n, ((Dset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat
      ≤ #{i ∈ range N | (Dset T P J).testBit i = true} := by
    rw [sum_toNat]
    refine Finset.card_le_card_of_injOn (fun k => Nat.nth Nat.Prime (k - 1)) ?_ ?_
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 h1
      have h5 : Nat.nth Nat.Prime (k - 1) < Nat.nth Nat.Prime n := hmono (by omega)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2⟩)
      show Nat.nth Nat.Prime (k - 1) < N
      omega
    · intro k hk k' hk' h
      have h1 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).1
      have h2 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hk')).1
      have h3 : k - 1 = k' - 1 := hinj h
      omega
  have hsum : ∑ k ∈ Icc 2 n,
      ((((Uset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ)
        - (((Dset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ))
      ≤ ∑ k ∈ Icc 2 n,
        ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hk
    have h5 : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime n := hmono.monotone h4
    exact term_ge J hP k h3 (by omega)
  have ha : OeisA92243.a n = ∑ k ∈ Icc 2 n,
      ((OeisA92243.primeGap k : ℤ) - (OeisA92243.primeGap (k - 1) : ℤ)).sign := by
    unfold OeisA92243.a
    rw [ite_eq_right (by omega)]
  rw [ha]
  refine le_trans ?_ hsum
  rw [Finset.sum_sub_distrib]
  have hU' : (#{i ∈ range N | (Uset T P J).testBit i = true} : ℤ)
      ≤ ∑ k ∈ Icc 2 n, (((Uset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ) := by
    exact_mod_cast hU
  have hD' : ∑ k ∈ Icc 2 n, (((Dset T P J).testBit (Nat.nth Nat.Prime (k - 1))).toNat : ℤ)
      ≤ (#{i ∈ range N | (Dset T P J).testBit i = true} : ℤ) := by
    exact_mod_cast hD
  exact sub_le_sub hU' hD'

/-! ### The computation -/

/-- The whole computation: more primes in `Uset` than in `Dset`, more than 250000 primes
in `[3, T)`, and `T` is prime. -/
def check (T J w m : ℕ) : Bool :=
  decide (popc w (mult w m) (Dset T (bigP T) J) w < popc w (mult w m) (Uset T (bigP T) J) w) &&
  (decide (250000 < popc w (mult w m) (Pmid T (bigP T)) w) && (bigP T).testBit T)

theorem main (T J w m : ℕ) (hT : T + 1 ≤ 4202500) (hw : 1 ≤ w) (hm : m < 2 ^ w - 1)
    (hTN : T ≤ w * m) (hc : check T J w m = true) :
    ∃ n > 250000, OeisA92243.a n > 0 := by
  have hP := testBit_bigP T hT
  rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    popc_card w m _ hw hm, popc_card w m _ hw hm, popc_card w m _ hw hm] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hTp : T.Prime := (hP T le_rfl).1 h3
  have h4 : #{i ∈ range (w * m) | (Pmid T (bigP T)).testBit i = true}
      ≤ Nat.count Nat.Prime T := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro i hi
    have h5 := (Finset.mem_filter.1 hi).2
    rw [testBit_Pmid] at h5
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h5.2.1, (hP i h5.2.1.le).1 h5.2.2⟩
  refine ⟨Nat.count Nat.Prime T, by omega, ?_⟩
  have h6 := score_ge J (w * m) hTp hTN hP (by omega)
  have h7 : (#{i ∈ range (w * m) | (Dset T (bigP T) J).testBit i = true} : ℤ)
      < (#{i ∈ range (w * m) | (Uset T (bigP T) J).testBit i = true} : ℤ) := by
    exact_mod_cast h1
  show 0 < OeisA92243.a (Nat.count Nat.Prime T)
  omega

theorem key : check 3666581 72 19 200000 = true := by decide +kernel

theorem solution : type_of% @OeisA92243.conjecture1 := by
  have h := main 3666581 72 19 200000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) key
  exact h

end Swarm
