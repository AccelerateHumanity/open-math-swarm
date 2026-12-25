import Mathlib

namespace Swarm

open Finset

/-- `A ⊆ Z_N` is `{x, 2x, …, (d-1)x}`-free: there is no `x ∈ Z_N` for which all of
`x, 2x, …, (d-1)x` lie in `A`. -/
def MultiplesFree (d N : ℕ) (A : Finset (ZMod N)) : Prop :=
  ¬ ∃ x : ZMod N, ∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → (j : ZMod N) * x ∈ A

/-- The bound of the conjecture for one fixed `d`: for every positive multiple `N` of `d`, each
`{x, 2x, …, (d-1)x}`-free `A ⊆ Z_N` has `|A| ≤ (d-1)/d · N`. -/
def BoundFor (d : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → d ∣ N → ∀ A : Finset (ZMod N), MultiplesFree d N A →
    (A.card : ℚ) ≤ ((d : ℚ) - 1) / d * N

/-- Conjecture 3 of Y. Meng, "A note on cube-free problems", arXiv:2311.12318v2:
let `A` be a `{x, 2x, …, (d-1)x}`-free subset of `Z_N` where `d ∣ N`; then
`|A| ≤ (d-1)/d · N`. (Here `d ≥ 2`, so that the pattern is nonempty.) -/
def Statement : Prop := ∀ d : ℕ, 2 ≤ d → BoundFor d

/-! ### Counterexamples for every `d ≥ 5` -/

lemma counter_of_pred (d N : ℕ) (hd : 0 < d) (hN : 0 < N) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ n, P (n % N) ↔ P n)
    (hit : ∀ n, ∃ j, 1 ≤ j ∧ j ≤ d - 1 ∧ P (j * n))
    (hcount : (((range N).filter P).card : ℚ) < N / d) :
    ∃ A : Finset (ZMod N), MultiplesFree d N A ∧ ((d : ℚ) - 1) / d * N < A.card := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨univ.filter (fun x : ZMod N => ¬ P x.val), ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨j, h1, h2, h3⟩ := hit x.val
    have := hx j h1 h2
    rw [mem_filter] at this
    apply this.2
    have e : ((j : ZMod N) * x).val = (j * x.val) % N := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [← Nat.cast_mul, ZMod.val_natCast]
    rw [e, hper]
    exact h3
  · have h1 : (univ.filter (fun x : ZMod N => P x.val)).card = ((range N).filter P).card := by
      apply card_bij (fun x _ => x.val)
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, mem_range] at hx ⊢
        exact ⟨ZMod.val_lt x, hx⟩
      · intro x _ y _ h
        exact ZMod.val_injective N h
      · intro b hb
        simp only [mem_filter, mem_range] at hb
        exact ⟨(b : ZMod N), by simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb.1, hb.2],
          by simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb.1]⟩
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod N)))
      (fun x : ZMod N => P x.val)
    rw [h1, card_univ, ZMod.card] at h2
    have h3 : (((range N).filter P).card : ℚ)
        + ((univ.filter (fun x : ZMod N => ¬ P x.val)).card : ℚ) = N := by exact_mod_cast h2
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h4 : ((d : ℚ) - 1) / d * N = N - N / d := by field_simp
    rw [h4]
    linarith

/-- Indicator of `k ∣ n`. -/
def D (k n : ℕ) : ℚ := if k ∣ n then 1 else 0

lemma sum_D (N k : ℕ) (hk : k ∣ N) (hN : 0 < N) : ∑ n ∈ range N, D k n = (N : ℚ) / k := by
  obtain ⟨M, rfl⟩ := hk
  have hk0 : 0 < k := Nat.pos_of_mul_pos_right hN |> fun _ => by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hN
    · exact h
  have : ∑ n ∈ range (k * M), D k n = (((range (k * M)).filter (fun n => k ∣ n)).card : ℚ) := by
    simp [D]
  rw [this]
  have h2 : (range (k * M)).filter (fun n => k ∣ n) = (range M).image (fun i => k * i) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h, c, rfl⟩
      exact ⟨c, Nat.lt_of_mul_lt_mul_left h, rfl⟩
    · rintro ⟨c, h, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left h hk0, dvd_mul_right _ _⟩
  rw [h2, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hk0 h), card_range]
  have : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
  push_cast
  field_simp

lemma D_mul (a b n : ℕ) (h : Nat.Coprime a b) : D (a * b) n = D a n * D b n := by
  unfold D
  have : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
  by_cases h1 : a ∣ n <;> by_cases h2 : b ∣ n <;> simp [this, h1, h2]

lemma D_nonneg (a n : ℕ) : 0 ≤ D a n := by unfold D; split_ifs <;> norm_num

lemma D_anti (a b n : ℕ) (h : a ∣ b) : D b n ≤ D a n := by
  unfold D
  by_cases h1 : b ∣ n
  · simp [h1, h.trans h1]
  · simp only [h1, ite_false]; split_ifs <;> norm_num

lemma D_one {a n : ℕ} (h : a ∣ n) : D a n = 1 := by simp [D, h]
lemma D_zero {a n : ℕ} (h : ¬ a ∣ n) : D a n = 0 := by simp [D, h]

/-- First deleted set: `v₂(n) = m-1` or `v₂(n) ≥ 2m-1`, with `m = k+1`. -/
def P1 (k n : ℕ) : Prop := (2 ^ k ∣ n ∧ ¬ 2 ^ (k + 1) ∣ n) ∨ 2 ^ (2 * k + 1) ∣ n

instance (k : ℕ) : DecidablePred (P1 k) := fun n => by unfold P1; infer_instance

lemma two_pow_dvd (i a u : ℕ) (hu : ¬ 2 ∣ u) : 2 ^ i ∣ 2 ^ a * u ↔ i ≤ a := by
  constructor
  · intro h
    have h2 : Nat.Coprime (2 ^ i) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (h2.dvd_of_dvd_mul_right h)
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 h) u

lemma P1_hit (k n : ℕ) : ∃ i ≤ k, P1 k (2 ^ i * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Nat.zero_le _, Or.inr (by simp)⟩
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have key : ∀ i, 2 ^ i * (2 ^ a * u) = 2 ^ (i + a) * u := fun i => by ring
  simp only [P1, key, two_pow_dvd _ _ _ hu]
  by_cases h : a ≤ k
  · exact ⟨k - a, by omega, by omega⟩
  · exact ⟨k, le_rfl, by omega⟩

/-- Second deleted set (with `m = k+2`), depending on `v₂(n)` and `min(v₃(n), 2)`. -/
def P2 (k n : ℕ) : Prop :=
  (¬ 3 ∣ n ∧ ((2 ^ (k + 2) ∣ n ∧ ¬ 2 ^ (k + 3) ∣ n) ∨ (2 ^ (2 * k + 4) ∣ n ∧ ¬ 2 ^ (2 * k + 5) ∣ n)
      ∨ 2 ^ (3 * k + 6) ∣ n)) ∨
  (3 ∣ n ∧ ¬ 9 ∣ n ∧ ((2 ^ k ∣ n ∧ ¬ 2 ^ (k + 1) ∣ n) ∨ (2 ^ (2 * k + 3) ∣ n ∧ ¬ 2 ^ (2 * k + 4) ∣ n)
      ∨ 2 ^ (3 * k + 5) ∣ n)) ∨
  (9 ∣ n ∧ ((2 ^ (k + 1) ∣ n ∧ ¬ 2 ^ (k + 2) ∣ n) ∨ (2 ^ (2 * k + 3) ∣ n ∧ ¬ 2 ^ (2 * k + 4) ∣ n)
      ∨ 2 ^ (3 * k + 5) ∣ n))

instance (k : ℕ) : DecidablePred (P2 k) := fun n => by unfold P2; infer_instance

lemma three_dvd (i n : ℕ) : 3 ∣ 2 ^ i * n ↔ 3 ∣ n :=
  ⟨fun h => (Nat.Coprime.pow_right i (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h,
    fun h => Dvd.dvd.mul_left h _⟩

lemma nine_dvd (i n : ℕ) : 9 ∣ 2 ^ i * n ↔ 9 ∣ n :=
  ⟨fun h => (Nat.Coprime.pow_right i (by norm_num : Nat.Coprime 9 2)).dvd_of_dvd_mul_left h,
    fun h => Dvd.dvd.mul_left h _⟩

lemma P2_hit (k n : ℕ) :
    (∃ i ≤ k + 1, P2 k (2 ^ i * n)) ∨ (∃ i ≤ k, P2 k (3 * 2 ^ i * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left; exact ⟨0, Nat.zero_le _, by simp [P2]⟩
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have hu3 : ¬ 2 ∣ 3 * u := by omega
  have key : ∀ i, 2 ^ i * (2 ^ a * u) = 2 ^ (i + a) * u := fun i => by ring
  have key3 : ∀ i, 3 * 2 ^ i * (2 ^ a * u) = 2 ^ (i + a) * (3 * u) := fun i => by ring
  simp only [P2, key, key3, two_pow_dvd _ _ _ hu, two_pow_dvd _ _ _ hu3, three_dvd, nine_dvd]
  by_cases h3 : 3 ∣ u
  · by_cases h9 : 9 ∣ u
    · left
      by_cases h1 : a ≤ k + 1
      · exact ⟨k + 1 - a, by omega, by omega⟩
      by_cases h2 : a ≤ 2 * k + 3
      · exact ⟨2 * k + 3 - a, by omega, by omega⟩
      · exact ⟨k + 1, by omega, by omega⟩
    · by_cases h1 : a ≤ k
      · left; exact ⟨k - a, by omega, by omega⟩
      by_cases h1' : a = k + 1
      · right; exact ⟨0, by omega, by omega⟩
      left
      by_cases h2 : a ≤ 2 * k + 3
      · exact ⟨2 * k + 3 - a, by omega, by omega⟩
      · exact ⟨k + 1, by omega, by omega⟩
  · by_cases h0 : a = 0
    · right; exact ⟨k, by omega, by omega⟩
    left
    by_cases h1 : a ≤ k + 2
    · exact ⟨k + 2 - a, by omega, by omega⟩
    by_cases h2 : a ≤ 2 * k + 4
    · exact ⟨2 * k + 4 - a, by omega, by omega⟩
    · exact ⟨k + 1, by omega, by omega⟩

lemma P1_per (k N : ℕ) (hk : 0 < k) (hN : 2 ^ (2 * k + 1) ∣ N) (n : ℕ) : P1 k (n % N) ↔ P1 k n := by
  have h : ∀ i ≤ 2 * k + 1, (2 ^ i ∣ n % N ↔ 2 ^ i ∣ n) := fun i hi =>
    Nat.dvd_mod_iff ((pow_dvd_pow 2 hi).trans hN)
  unfold P1
  rw [h k (by omega), h (k + 1) (by omega), h (2 * k + 1) (by omega)]

lemma P2_per (k N : ℕ) (hN : 2 ^ (3 * k + 6) ∣ N) (h9 : 9 ∣ N) (n : ℕ) :
    P2 k (n % N) ↔ P2 k n := by
  have h : ∀ i ≤ 3 * k + 6, (2 ^ i ∣ n % N ↔ 2 ^ i ∣ n) := fun i hi =>
    Nat.dvd_mod_iff ((pow_dvd_pow 2 hi).trans hN)
  have h9' : 9 ∣ n % N ↔ 9 ∣ n := Nat.dvd_mod_iff h9
  have h3' : 3 ∣ n % N ↔ 3 ∣ n := Nat.dvd_mod_iff ((by norm_num : 3 ∣ 9).trans h9)
  unfold P2
  rw [h9', h3', h k (by omega), h (k + 1) (by omega), h (k + 2) (by omega), h (k + 3) (by omega),
    h (2 * k + 3) (by omega), h (2 * k + 4) (by omega), h (2 * k + 5) (by omega),
    h (3 * k + 5) (by omega), h (3 * k + 6) (by omega)]

lemma card_eq_sum (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((range N).filter P).card : ℚ) = ∑ n ∈ range N, if P n then (1 : ℚ) else 0 := by
  simp

lemma P1_count (k N : ℕ) (hN : 0 < N) (hdvd : 2 ^ (2 * k + 1) ∣ N) (hk : 0 < k) :
    (((range N).filter (P1 k)).card : ℚ)
      ≤ N / 2 ^ k - N / 2 ^ (k + 1) + N / 2 ^ (2 * k + 1) := by
  have h : ∀ i ≤ 2 * k + 1, ∑ n ∈ range N, D (2 ^ i) n = (N : ℚ) / 2 ^ i := fun i hi => by
    rw [sum_D N _ ((pow_dvd_pow 2 hi).trans hdvd) hN]; push_cast; rfl
  rw [card_eq_sum, ← h k (by omega), ← h (k + 1) (by omega), ← h (2 * k + 1) (by omega),
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have a1 := D_anti (2 ^ k) (2 ^ (k + 1)) n (pow_dvd_pow 2 (by omega))
  have a2 := D_nonneg (2 ^ (2 * k + 1)) n
  split_ifs with hP
  · rcases hP with ⟨h1, h2⟩ | h1
    · rw [D_one h1, D_zero h2]; linarith
    · rw [D_one h1]; linarith
  · linarith

lemma P2_count (k N : ℕ) (hN : 0 < N) (hdvd : 9 * 2 ^ (3 * k + 6) ∣ N) :
    (((range N).filter (P2 k)).card : ℚ)
      ≤ (2 / 3) * (N / 2 ^ (k + 2) - N / 2 ^ (k + 3) + N / 2 ^ (2 * k + 4) - N / 2 ^ (2 * k + 5)
          + N / 2 ^ (3 * k + 6))
        + (2 / 9) * (N / 2 ^ k - N / 2 ^ (k + 1) + N / 2 ^ (2 * k + 3) - N / 2 ^ (2 * k + 4)
          + N / 2 ^ (3 * k + 5))
        + (1 / 9) * (N / 2 ^ (k + 1) - N / 2 ^ (k + 2) + N / 2 ^ (2 * k + 3) - N / 2 ^ (2 * k + 4)
          + N / 2 ^ (3 * k + 5)) := by
  have hd2 : ∀ i ≤ 3 * k + 6, 9 * 2 ^ i ∣ N := fun i hi =>
    (Nat.mul_dvd_mul_left 9 (pow_dvd_pow 2 hi)).trans hdvd
  have h : ∀ i ≤ 3 * k + 6, ∑ n ∈ range N, D (2 ^ i) n = (N : ℚ) / 2 ^ i := fun i hi => by
    rw [sum_D N _ ((Dvd.intro_left 9 rfl).trans (hd2 i hi)) hN]; push_cast; rfl
  have h3 : ∀ i ≤ 3 * k + 6, ∑ n ∈ range N, D 3 n * D (2 ^ i) n = (N : ℚ) / 2 ^ i / 3 :=
    fun i hi => by
      simp_rw [← D_mul 3 (2 ^ i) _ (Nat.Coprime.pow_right i (by norm_num))]
      rw [sum_D N _ ((Nat.mul_dvd_mul_right (by norm_num : 3 ∣ 9) _).trans (hd2 i hi)) hN]
      push_cast; field_simp
  have h9 : ∀ i ≤ 3 * k + 6, ∑ n ∈ range N, D 9 n * D (2 ^ i) n = (N : ℚ) / 2 ^ i / 9 :=
    fun i hi => by
      simp_rw [← D_mul 9 (2 ^ i) _ (Nat.Coprime.pow_right i (by norm_num))]
      rw [sum_D N _ (hd2 i hi) hN]
      push_cast; field_simp
  have pt : ∀ n, (if P2 k n then (1 : ℚ) else 0) ≤
      (1 - D 3 n) * (D (2 ^ (k + 2)) n - D (2 ^ (k + 3)) n + D (2 ^ (2 * k + 4)) n
        - D (2 ^ (2 * k + 5)) n + D (2 ^ (3 * k + 6)) n)
      + (D 3 n - D 9 n) * (D (2 ^ k) n - D (2 ^ (k + 1)) n + D (2 ^ (2 * k + 3)) n
        - D (2 ^ (2 * k + 4)) n + D (2 ^ (3 * k + 5)) n)
      + D 9 n * (D (2 ^ (k + 1)) n - D (2 ^ (k + 2)) n + D (2 ^ (2 * k + 3)) n
        - D (2 ^ (2 * k + 4)) n + D (2 ^ (3 * k + 5)) n) := by
    intro n
    have a1 := D_anti (2 ^ k) (2 ^ (k + 1)) n (pow_dvd_pow 2 (by omega))
    have a2 := D_anti (2 ^ (k + 1)) (2 ^ (k + 2)) n (pow_dvd_pow 2 (by omega))
    have a3 := D_anti (2 ^ (k + 2)) (2 ^ (k + 3)) n (pow_dvd_pow 2 (by omega))
    have a4 := D_anti (2 ^ (2 * k + 3)) (2 ^ (2 * k + 4)) n (pow_dvd_pow 2 (by omega))
    have a5 := D_anti (2 ^ (2 * k + 4)) (2 ^ (2 * k + 5)) n (pow_dvd_pow 2 (by omega))
    have a6 := D_nonneg (2 ^ (3 * k + 5)) n
    have a7 := D_nonneg (2 ^ (3 * k + 6)) n
    by_cases h3 : 3 ∣ n
    · by_cases h9 : 9 ∣ n
      · rw [D_one h3, D_one h9]
        split_ifs with hP
        · rcases hP with h | h | ⟨-, h⟩
          · exact absurd h3 h.1
          · exact absurd h9 h.2.1
          · rcases h with ⟨u, v⟩ | ⟨u, v⟩ | u
            · rw [D_one u, D_zero v] at *; linarith
            · rw [D_one u, D_zero v] at *; linarith
            · rw [D_one u] at *; linarith
        · linarith
      · rw [D_one h3, D_zero h9]
        split_ifs with hP
        · rcases hP with h | ⟨-, -, h⟩ | h
          · exact absurd h3 h.1
          · rcases h with ⟨u, v⟩ | ⟨u, v⟩ | u
            · rw [D_one u, D_zero v] at *; linarith
            · rw [D_one u, D_zero v] at *; linarith
            · rw [D_one u] at *; linarith
          · exact absurd h.1 h9
        · linarith
    · have h9 : ¬ 9 ∣ n := fun h => h3 ((by norm_num : 3 ∣ 9).trans h)
      rw [D_zero h3, D_zero h9]
      split_ifs with hP
      · rcases hP with ⟨-, h⟩ | h | h
        · rcases h with ⟨u, v⟩ | ⟨u, v⟩ | u
          · rw [D_one u, D_zero v] at *; linarith
          · rw [D_one u, D_zero v] at *; linarith
          · rw [D_one u] at *; linarith
        · exact absurd h.1 h3
        · exact absurd h.1 h9
      · linarith
  rw [card_eq_sum]
  refine (sum_le_sum (fun n _ => pt n)).trans (le_of_eq ?_)
  simp only [sub_mul, mul_add, mul_sub, one_mul, sum_add_distrib, sum_sub_distrib]
  rw [h (k + 2) (by omega), h (k + 3) (by omega),
    h (2 * k + 4) (by omega), h (2 * k + 5) (by omega), h (3 * k + 6) (by omega),
    h3 k (by omega), h3 (k + 1) (by omega), h3 (k + 2) (by omega), h3 (k + 3) (by omega),
    h3 (2 * k + 3) (by omega), h3 (2 * k + 4) (by omega), h3 (2 * k + 5) (by omega),
    h3 (3 * k + 5) (by omega), h3 (3 * k + 6) (by omega),
    h9 k (by omega), h9 (k + 1) (by omega), h9 (k + 2) (by omega),
    h9 (2 * k + 3) (by omega), h9 (2 * k + 4) (by omega), h9 (3 * k + 5) (by omega)]
  ring

/-- For every `d ≥ 5` the bound fails for all positive multiples `N` of a suitable multiple
of `d`. -/
theorem counterexamples (d : ℕ) (hd : 5 ≤ d) : ∃ M : ℕ, 0 < M ∧ d ∣ M ∧ ∀ N : ℕ, 0 < N → M ∣ N →
    ∃ A : Finset (ZMod N), MultiplesFree d N A ∧ ((d : ℚ) - 1) / d * N < A.card := by
  -- `2 ^ (k+1) < d ≤ 2 ^ (k+2)`
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, 1 ≤ k ∧ 2 ^ (k + 1) < d ∧ d ≤ 2 ^ (k + 2) := by
    have h1 : Nat.clog 2 d ≥ 3 := by
      by_contra h
      have : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by norm_num) d
      have h' : 2 ^ Nat.clog 2 d ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨Nat.clog 2 d - 2, by omega, ?_, ?_⟩
    · have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d)
      have e : Nat.clog 2 d - 2 + 1 = (Nat.clog 2 d).pred := by
        rw [Nat.pred_eq_sub_one]; omega
      rw [e]; exact this
    · have := Nat.le_pow_clog (b := 2) (by norm_num) d
      have e : Nat.clog 2 d - 2 + 2 = Nat.clog 2 d := by omega
      rw [e]; exact this
  have hdQ : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hq2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have hq2Q : (2 : ℚ) ≤ 2 ^ k := by exact_mod_cast hq2
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  by_cases hc : d ≤ 3 * 2 ^ k
  · refine ⟨2 ^ (2 * (k + 1) + 1) * d, by positivity, Dvd.intro_left _ rfl, ?_⟩
    intro N hN hMN
    have hdv : 2 ^ (2 * (k + 1) + 1) ∣ N := (dvd_mul_right _ _).trans hMN
    refine counter_of_pred d N (by omega) hN (P1 (k + 1)) (P1_per (k + 1) N (by omega) hdv) ?_ ?_
    · intro n
      obtain ⟨i, hi, h⟩ := P1_hit (k + 1) n
      have : 2 ^ i ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) hi
      exact ⟨2 ^ i, Nat.one_le_two_pow, by omega, h⟩
    · refine (P1_count (k + 1) N hN hdv (by omega)).trans_lt ?_
      have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
      have hcQ : (d : ℚ) ≤ 3 * 2 ^ k := by exact_mod_cast hc
      have h1 : (N : ℚ) / (3 * 2 ^ k) ≤ N / d := div_le_div_of_nonneg_left hNQ.le hdQ hcQ
      refine lt_of_lt_of_le ?_ h1
      have p1 : (2 : ℚ) ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
      have p2 : (2 : ℚ) ^ (2 * (k + 1) + 1) = 8 * (2 ^ k * 2 ^ k) := by ring
      have p3 : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [p1, p2, p3]
      generalize (2 : ℚ) ^ k = q at *
      have hq : 0 < q := by linarith
      have : (N : ℚ) / (3 * q) - (N / (2 * q) - N / (4 * q) + N / (8 * (q * q)))
          = N * (2 * q - 3) / (24 * (q * q)) := by field_simp; ring
      have h2 : 0 < N * (2 * q - 3) / (24 * (q * q)) := by
        apply div_pos (mul_pos hNQ (by linarith)) (by positivity)
      linarith
  · refine ⟨9 * 2 ^ (3 * k + 6) * d, by positivity, Dvd.intro_left _ rfl, ?_⟩
    intro N hN hMN
    have hdv : 9 * 2 ^ (3 * k + 6) ∣ N := (dvd_mul_right _ _).trans hMN
    refine counter_of_pred d N (by omega) hN (P2 k) (P2_per k N
      ((Dvd.intro_left 9 rfl).trans hdv) ((dvd_mul_right _ _).trans hdv)) ?_ ?_
    · intro n
      rcases P2_hit k n with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · have : 2 ^ i ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) hi
        exact ⟨2 ^ i, Nat.one_le_two_pow, by omega, h⟩
      · have h1 : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hi
        have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        exact ⟨3 * 2 ^ i, by omega, by omega, h⟩
    · refine (P2_count k N hN hdv).trans_lt ?_
      have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
      have hcQ : (d : ℚ) ≤ 4 * 2 ^ k := by rw [e2] at hk3; exact_mod_cast hk3
      have h1 : (N : ℚ) / (4 * 2 ^ k) ≤ N / d := div_le_div_of_nonneg_left hNQ.le hdQ hcQ
      refine lt_of_lt_of_le ?_ h1
      have p1 : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by ring
      have p2 : (2 : ℚ) ^ (k + 2) = 4 * 2 ^ k := by ring
      have p3 : (2 : ℚ) ^ (k + 3) = 8 * 2 ^ k := by ring
      have p4 : (2 : ℚ) ^ (2 * k + 3) = 8 * (2 ^ k * 2 ^ k) := by ring
      have p5 : (2 : ℚ) ^ (2 * k + 4) = 16 * (2 ^ k * 2 ^ k) := by ring
      have p6 : (2 : ℚ) ^ (2 * k + 5) = 32 * (2 ^ k * 2 ^ k) := by ring
      have p7 : (2 : ℚ) ^ (3 * k + 5) = 32 * (2 ^ k * 2 ^ k * 2 ^ k) := by ring
      have p8 : (2 : ℚ) ^ (3 * k + 6) = 64 * (2 ^ k * 2 ^ k * 2 ^ k) := by ring
      rw [p1, p2, p3, p4, p5, p6, p7, p8]
      generalize (2 : ℚ) ^ k = q at *
      have hq : 0 < q := by linarith
      rw [← sub_pos]
      have : (N : ℚ) / (4 * q) - ((2 / 3) * (N / (4 * q) - N / (8 * q) + N / (16 * (q * q))
          - N / (32 * (q * q)) + N / (64 * (q * q * q)))
        + (2 / 9) * (N / q - N / (2 * q) + N / (8 * (q * q)) - N / (16 * (q * q))
          + N / (32 * (q * q * q)))
        + (1 / 9) * (N / (2 * q) - N / (4 * q) + N / (8 * (q * q)) - N / (16 * (q * q))
          + N / (32 * (q * q * q))))
          = N * (4 * (q * q) - 6 * q - 3) / (144 * (q * q * q)) := by field_simp; ring
      rw [this]
      apply div_pos (mul_pos hNQ (by nlinarith)) (by positivity)

/-! ### The bound holds for `d ≤ 4` -/

/-- Sum of `h` over one period. -/
def S (N : ℕ) (h : ℕ → ℚ) : ℚ := ∑ x ∈ range N, h x

lemma per_mod {N : ℕ} {h : ℕ → ℚ} (hp : ∀ x, h (x + N) = h x) (x : ℕ) : h (x % N) = h x :=
  (show Function.Periodic h N from hp).map_mod_nat x

lemma S_mul (d M : ℕ) (h : ℕ → ℚ) (hp : ∀ x, h (x + M) = h x) : S (d * M) h = d * S M h := by
  unfold S
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have : ∀ x ∈ range M, h (d * M + x) = h x := by
      intro x _
      rw [← per_mod hp (d * M + x), ← per_mod hp x]
      congr 1
      simp [Nat.add_mod]
    rw [sum_congr rfl this]
    push_cast; ring

lemma S_dvd (d M : ℕ) (hd : 0 < d) (h : ℕ → ℚ) :
    S (d * M) (fun x => if d ∣ x then h x else 0) = S M (fun x => h (d * x)) := by
  unfold S
  rw [← sum_filter]
  symm
  apply sum_bij (fun x _ => d * x)
  · intro a ha
    simp only [mem_filter, mem_range] at ha ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left ha hd, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    obtain ⟨hb1, c, rfl⟩ := hb
    exact ⟨c, by simpa using Nat.lt_of_mul_lt_mul_left hb1, rfl⟩
  · intros; rfl

lemma S_coprime (c N : ℕ) (hN : 0 < N) (hc : Nat.Coprime c N) (h : ℕ → ℚ)
    (hp : ∀ x, h (x + N) = h x) : S N (fun x => h (c * x)) = S N h := by
  unfold S
  have e : ∀ x ∈ range N, h (c * x) = h (c * x % N) := fun x _ => (per_mod hp _).symm
  rw [sum_congr rfl e]
  have hinj : Set.InjOn (fun x => c * x % N) (range N : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < N := by simpa using ha
    have hb' : b < N := by simpa using hb
    have h1 : c * a ≡ c * b [MOD N] := hab
    have h2 : a ≡ b [MOD N] := Nat.ModEq.cancel_left_of_coprime (by simpa using hc.symm) h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
    exact h2
  have himg : (range N).image (fun x => c * x % N) = range N := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_image, mem_range] at hy ⊢
      obtain ⟨x, _, rfl⟩ := hy
      exact Nat.mod_lt _ hN
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

lemma S_nonneg (N : ℕ) (h : ℕ → ℚ) (h0 : ∀ x, 0 ≤ h x) : 0 ≤ S N h :=
  sum_nonneg (fun x _ => h0 x)

lemma S_mono (N : ℕ) (g h : ℕ → ℚ) (h0 : ∀ x, g x ≤ h x) : S N g ≤ S N h :=
  sum_le_sum (fun x _ => h0 x)

lemma S_two (N : ℕ) (hN : 0 < N) (h : ℕ → ℚ) (h0 : ∀ x, 0 ≤ h x)
    (hp : ∀ x, h (x + N) = h x) : S N (fun x => h (2 * x)) ≤ 2 * S N h := by
  by_cases h2 : 2 ∣ N
  · obtain ⟨M, rfl⟩ := h2
    rw [S_mul 2 M (fun x => h (2 * x)) (fun x => by rw [mul_add, hp]), ← S_dvd 2 M (by norm_num) h]
    have : S (2 * M) (fun x => if 2 ∣ x then h x else 0) ≤ S (2 * M) h :=
      S_mono _ _ _ (fun x => by split_ifs; exacts [le_rfl, h0 x])
    push_cast; linarith
  · rw [S_coprime 2 N hN ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2) h hp]
    linarith [S_nonneg N h h0]

lemma S_add (N : ℕ) (g h : ℕ → ℚ) : S N (fun x => g x + h x) = S N g + S N h := sum_add_distrib

lemma S_one (N : ℕ) : S N (fun _ => 1) = N := by simp [S]

/-- Case `3 ∤ N` of the `{x,2x,3x}` bound. -/
lemma three_coprime (N : ℕ) (hN : 0 < N) (h3 : ¬ 3 ∣ N) (h : ℕ → ℚ) (h0 : ∀ x, 0 ≤ h x)
    (hp : ∀ x, h (x + N) = h x) (hit : ∀ x, 1 ≤ h x + h (2 * x) + h (3 * x)) :
    (N : ℚ) ≤ 4 * S N h := by
  have a := S_mono N _ _ hit
  rw [S_one, S_add N (fun x => h x + h (2 * x)) (fun x => h (3 * x)),
    S_add N h (fun x => h (2 * x)),
    S_coprime 3 N hN ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3) h hp] at a
  linarith [S_two N hN h h0 hp]

/-- A nonnegative `N`-periodic weight with `h x + h (2x) + h (3x) ≥ 1` has mean at least `1/4`. -/
lemma quarter : ∀ N : ℕ, 0 < N → ∀ h : ℕ → ℚ, (∀ x, 0 ≤ h x) → (∀ x, h (x + N) = h x) →
    (∀ x, 1 ≤ h x + h (2 * x) + h (3 * x)) → (N : ℚ) ≤ 4 * S N h := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN h h0 hp hit
  by_cases h3 : 3 ∣ N
  swap
  · exact three_coprime N hN h3 h h0 hp hit
  obtain ⟨M, rfl⟩ := h3
  have hM : 0 < M := by omega
  -- part of `h` off the multiples of three
  let g : ℕ → ℚ := fun x => if 3 ∣ x then 0 else h x
  have g0 : ∀ x, 0 ≤ g x := fun x => by simp only [g]; split_ifs; exacts [le_rfl, h0 x]
  have gp : ∀ x, g (x + 3 * M) = g x := fun x => by
    simp only [g, hp, Nat.dvd_add_left (dvd_mul_right 3 M)]
  have hS : S (3 * M) h = S (3 * M) g + S M (fun x => h (3 * x)) := by
    rw [← S_dvd 3 M (by norm_num) h, ← S_add]
    unfold S; apply sum_congr rfl; intro x _
    simp only [g]; split_ifs <;> simp
  have h3p : ∀ x, h (3 * (x + M)) = h (3 * x) := fun x => by rw [mul_add, hp]
  have hS3 : S (3 * M) (fun x => h (3 * x)) = 3 * S M (fun x => h (3 * x)) := by
    rw [S_mul 3 M (fun x => h (3 * x)) h3p]; norm_num
  have h9 : S (3 * M) (fun x => if 3 ∣ x then h (3 * x) else 0)
      = S M (fun x => h (3 * (3 * x))) := S_dvd 3 M (by norm_num) (fun x => h (3 * x))
  have h1 : S (3 * M) (fun x => if 3 ∣ x then (1 : ℚ) else 0) = M := by
    rw [S_dvd 3 M (by norm_num) (fun _ => 1), S_one]
  have main : S (3 * M) (fun _ => 1) + S (3 * M) (fun x => if 3 ∣ x then h (3 * x) else 0)
      ≤ S (3 * M) (fun x => if 3 ∣ x then (1 : ℚ) else 0) + S (3 * M) g
        + S (3 * M) (fun x => g (2 * x)) + S (3 * M) (fun x => h (3 * x)) := by
    rw [← S_add, ← S_add, ← S_add, ← S_add]
    apply S_mono
    intro x
    have e : 3 ∣ 2 * x ↔ 3 ∣ x := by omega
    simp only [g, e]
    split_ifs
    · linarith
    · linarith [hit x]
  rw [S_one, h9, h1, hS3] at main
  have two := S_two (3 * M) hN g g0 gp
  push_cast at main ⊢
  by_cases h3M : 3 ∣ M
  · obtain ⟨L, rfl⟩ := h3M
    have hL : 0 < L := by omega
    have p9 : ∀ x, h (3 * (3 * (x + L))) = h (3 * (3 * x)) := fun x => by
      rw [show 3 * (3 * (x + L)) = 3 * (3 * x) + 3 * (3 * L) by ring, hp]
    have i := ih L (by omega) hL (fun x => h (3 * (3 * x))) (fun x => h0 _) p9 (fun x => by
      have := hit (3 * (3 * x))
      rw [show 2 * (3 * (3 * x)) = 3 * (3 * (2 * x)) by ring] at this
      exact this)
    rw [S_mul 3 L (fun x => h (3 * (3 * x))) p9] at main
    push_cast at main ⊢
    linarith
  · have i := three_coprime M hM h3M (fun x => h (3 * x)) (fun x => h0 _) h3p (fun x => by
      have := hit (3 * x)
      rw [show 2 * (3 * x) = 3 * (2 * x) by ring] at this
      exact this)
    rw [S_coprime 3 M hM ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3M)
      (fun x => h (3 * x)) h3p] at main
    linarith

/-- Indicator of the complement of `A`, lifted to `ℕ`. -/
noncomputable def ind (N : ℕ) (A : Finset (ZMod N)) (n : ℕ) : ℚ :=
  if (n : ZMod N) ∈ A then 0 else 1

lemma ind_nonneg (N : ℕ) (A : Finset (ZMod N)) (n : ℕ) : 0 ≤ ind N A n := by
  unfold ind; split_ifs <;> norm_num

lemma ind_per (N : ℕ) (A : Finset (ZMod N)) (n : ℕ) : ind N A (n + N) = ind N A n := by
  simp [ind]

lemma S_ind (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) : S N (ind N A) = N - A.card := by
  have : NeZero N := ⟨hN.ne'⟩
  have h1 : S N (ind N A) = ∑ x : ZMod N, if x ∈ A then (0 : ℚ) else 1 := by
    unfold S ind
    symm
    apply sum_bij (fun (x : ZMod N) _ => x.val)
    · intro x _; simpa using ZMod.val_lt x
    · intro x _ y _ h; exact ZMod.val_injective N h
    · intro b hb
      exact ⟨(b : ZMod N), mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simpa using hb)]⟩
    · intro x _; rw [ZMod.natCast_zmod_val]
  have h2 : ∀ x : ZMod N, (if x ∈ A then (0 : ℚ) else 1) = 1 - if x ∈ A then 1 else 0 := by
    intro x; split_ifs <;> norm_num
  rw [h1, sum_congr rfl (fun x _ => h2 x), sum_sub_distrib]
  simp [ZMod.card]

/-- For every `N ≥ 1`, a `{x, 2x, 3x}`-free subset of `Z_N` has at most `3N/4` elements. -/
theorem bound_four (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : MultiplesFree 4 N A) :
    (A.card : ℚ) ≤ 3 / 4 * N := by
  have := quarter N hN (ind N A) (ind_nonneg N A) (ind_per N A) (fun x => by
    by_contra hlt
    apply hA
    refine ⟨(x : ZMod N), fun j h1 h2 => ?_⟩
    have a1 := ind_nonneg N A x
    have a2 := ind_nonneg N A (2 * x)
    have a3 := ind_nonneg N A (3 * x)
    have mem : ∀ n, ind N A n < 1 → (n : ZMod N) ∈ A := fun n hn => by
      by_contra h; simp [ind, h] at hn
    rw [← Nat.cast_mul]
    apply mem
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [one_mul]; linarith
    · linarith
    · linarith)
  rw [S_ind N hN A] at this
  linarith

/-- For every `N ≥ 1`, a `{x, 2x}`-free subset of `Z_N` has at most `2N/3` elements. -/
theorem bound_three (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : MultiplesFree 3 N A) :
    (A.card : ℚ) ≤ 2 / 3 * N := by
  have hit : ∀ x, 1 ≤ ind N A x + ind N A (2 * x) := fun x => by
    by_contra hlt
    apply hA
    refine ⟨(x : ZMod N), fun j h1 h2 => ?_⟩
    have a1 := ind_nonneg N A x
    have a2 := ind_nonneg N A (2 * x)
    have mem : ∀ n, ind N A n < 1 → (n : ZMod N) ∈ A := fun n hn => by
      by_contra h; simp [ind, h] at hn
    rw [← Nat.cast_mul]
    apply mem
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl
    · rw [one_mul]; linarith
    · linarith
  have a := S_mono N _ _ hit
  rw [S_one, S_add N (ind N A) (fun x => ind N A (2 * x))] at a
  have b := S_two N hN (ind N A) (ind_nonneg N A) (ind_per N A)
  rw [S_ind N hN A] at a b
  linarith

/-- Complete answer: for `d ≥ 2`, the bound of Conjecture 3 holds for `d` exactly when `d ≤ 4`. -/
theorem boundFor_iff (d : ℕ) (hd : 2 ≤ d) : BoundFor d ↔ d ≤ 4 := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨M, hM, hdM, hc⟩ := counterexamples d (by omega)
    obtain ⟨A, hA, hcard⟩ := hc M hM dvd_rfl
    exact absurd (h M hM hdM A hA) (not_le.2 hcard)
  · intro h N hN _ A hA
    have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl | rfl
    · have hempty : A = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        apply hA
        refine ⟨x, fun j h1 h2 => ?_⟩
        have : j = 1 := by omega
        subst this; simpa using hx
      rw [hempty]; push_cast
      have : (0 : ℚ) ≤ N := by positivity
      simp only [card_empty, Nat.cast_zero]; linarith
    · have := bound_three N hN A hA
      push_cast; linarith
    · have := bound_four N hN A hA
      push_cast; linarith

/-- Conjecture 3 is false (already for `d = 5`, and in fact for every `d ≥ 5`). -/
theorem solution : ¬ Statement := fun h => by
  have := (boundFor_iff 5 (by norm_num)).1 (h 5 (by norm_num))
  omega

end Swarm
