import FormalConjectures.ErdosProblems.«160»

/-!
Erdős Problem 160: an explicit upper bound for `h n` that beats `n ^ (2/3)`.

There is a colouring of `ℤ/19` with seven colours in which every four-term progression
`x, x+d, x+2d, x+3d` with `d ≠ 0` receives at least three distinct colours.
Colour a natural number by the tuple of the colours of its base-19 digits.  If `19 ^ i` is the
exact power of `19` dividing the difference of a progression, the `i`-th digits of its four
terms form a non-trivial progression modulo `19`, so they already have three distinct colours.
Hence `h n ≤ 7 ^ (log₁₉ n + 1) ≤ 7 * n ^ (log 7 / log 19)`, and `7 ^ 3 < 19 ^ 2`.
-/

namespace Swarm

open Filter Asymptotics

/-- The colouring of the residues modulo `19` by seven colours. -/
def col (x : ℕ) : ℕ :=
  [0, 0, 1, 2, 0, 0, 3, 1, 1, 2, 4, 2, 5, 3, 5, 6, 3, 4, 6].getD (x % 19) 0

theorem col_congr {x y : ℕ} (h : x % 19 = y % 19) : col x = col y := by
  unfold col
  rw [h]

theorem col_lt (x : ℕ) : col x < 7 := by
  have h : ∀ r < 19, col r < 7 := by decide
  rw [col_congr (show x % 19 = (x % 19) % 19 by omega)]
  exact h _ (Nat.mod_lt _ (by norm_num))

/-- The four numbers take at least three distinct values. -/
def Three (w x y z : ℕ) : Prop := 3 ≤ ({w, x, y, z} : Finset ℕ).card

instance (w x y z : ℕ) : Decidable (Three w x y z) :=
  inferInstanceAs (Decidable (3 ≤ ({w, x, y, z} : Finset ℕ).card))

theorem Three.of_map {w x y z : ℕ} (f : ℕ → ℕ) (h : Three (f w) (f x) (f y) (f z)) :
    Three w x y z := by
  unfold Three at *
  have h1 : ({f w, f x, f y, f z} : Finset ℕ) = ({w, x, y, z} : Finset ℕ).image f := by
    simp [Finset.image_insert]
  rw [h1] at h
  exact h.trans Finset.card_image_le

set_option maxRecDepth 100000 in
theorem col_ap : ∀ a < 19, ∀ d < 19, d ≠ 0 →
    Three (col a) (col (a + d)) (col (a + 2 * d)) (col (a + 3 * d)) := by
  decide +kernel

theorem col_ap' (a d : ℕ) (hd : ¬ 19 ∣ d) :
    Three (col a) (col (a + d)) (col (a + 2 * d)) (col (a + 3 * d)) := by
  have key := col_ap (a % 19) (Nat.mod_lt _ (by norm_num)) (d % 19)
    (Nat.mod_lt _ (by norm_num)) (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have e0 : col a = col (a % 19) := col_congr (by omega)
  have e1 : col (a + d) = col (a % 19 + d % 19) := col_congr (by omega)
  have e2 : col (a + 2 * d) = col (a % 19 + 2 * (d % 19)) := col_congr (by omega)
  have e3 : col (a + 3 * d) = col (a % 19 + 3 * (d % 19)) := col_congr (by omega)
  rw [e0, e1, e2, e3]
  exact key

/-- The colour of `x` read off from its lowest `t` digits in base `19`. -/
def dcol : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => col x + 7 * dcol t (x / 19)

theorem dcol_succ (t x : ℕ) : dcol (t + 1) x = col x + 7 * dcol t (x / 19) := rfl

theorem dcol_lt (t : ℕ) : ∀ x : ℕ, dcol t x < 7 ^ t := by
  induction t with
  | zero => intro x; simp [dcol]
  | succ t ih =>
    intro x
    have h1 := ih (x / 19)
    have h2 := col_lt x
    rw [dcol_succ, pow_succ]
    omega

theorem dcol_ap (t : ℕ) : ∀ a d : ℕ, d ≠ 0 → a + 3 * d < 19 ^ t →
    Three (dcol t a) (dcol t (a + d)) (dcol t (a + 2 * d)) (dcol t (a + 3 * d)) := by
  induction t with
  | zero =>
    intro a d hd h
    rw [pow_zero] at h
    omega
  | succ t ih =>
    intro a d hd h
    by_cases hdvd : 19 ∣ d
    · obtain ⟨e, rfl⟩ := hdvd
      have he : e ≠ 0 := by
        rintro rfl
        exact hd (by norm_num)
      have h' : a / 19 + 3 * e < 19 ^ t := by
        rw [pow_succ] at h
        omega
      have key := ih (a / 19) e he h'
      have q : ∀ x, dcol (t + 1) x / 7 = dcol t (x / 19) := by
        intro x
        have := col_lt x
        rw [dcol_succ]
        omega
      have e1 : (a + 19 * e) / 19 = a / 19 + e := by omega
      have e2 : (a + 2 * (19 * e)) / 19 = a / 19 + 2 * e := by omega
      have e3 : (a + 3 * (19 * e)) / 19 = a / 19 + 3 * e := by omega
      refine Three.of_map (fun x => x / 7) ?_
      show Three (dcol (t + 1) a / 7) (dcol (t + 1) (a + 19 * e) / 7)
        (dcol (t + 1) (a + 2 * (19 * e)) / 7) (dcol (t + 1) (a + 3 * (19 * e)) / 7)
      rw [q, q, q, q, e1, e2, e3]
      exact key
    · have q : ∀ x, dcol (t + 1) x % 7 = col x := by
        intro x
        have := col_lt x
        rw [dcol_succ]
        omega
      refine Three.of_map (fun x => x % 7) ?_
      show Three (dcol (t + 1) a % 7) (dcol (t + 1) (a + d) % 7)
        (dcol (t + 1) (a + 2 * d) % 7) (dcol (t + 1) (a + 3 * d) % 7)
      rw [q, q, q, q]
      exact col_ap' a d hdvd

/-- The colouring of `{1, …, n}` by base-19 digits. -/
def fcol (n t : ℕ) : Finset.Icc 1 n → Fin (7 ^ t) := fun x => ⟨dcol t x, dcol_lt t x⟩

theorem h_le (n t : ℕ) (hn : n < 19 ^ t) : Erdos160.erdos_160.h n ≤ 7 ^ t := by
  unfold Erdos160.erdos_160.h
  apply Nat.sInf_le
  refine ⟨fcol n t, ?_⟩
  rintro P ⟨hP, a, d, hcard, hPeq⟩
  have mem : ∀ m < 4, a + m * d ∈ P := by
    intro m hm
    rw [hPeq]
    exact ⟨m, by exact_mod_cast hm, by simp⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : P ⊆ {a} := by
      rw [hPeq]
      rintro x ⟨m, _, rfl⟩
      simp
    have h1 : P.encard ≤ 1 := (Set.encard_le_encard hsub).trans (by simp)
    have h2 : P.encard = 4 := hcard
    rw [h2] at h1
    exact absurd h1 (by norm_num)
  have bound : a + 3 * d ≤ n := by
    have h3 := hP (mem 3 (by norm_num))
    exact (Finset.mem_Icc.1 (Finset.mem_coe.1 h3)).2
  have key := dcol_ap t a d hd (lt_of_le_of_lt bound hn)
  have aux : ∀ m < 4, dcol t (a + m * d) ∈ Fin.val '' (fcol n t '' {k | (k : ℕ) ∈ P}) := by
    intro m hm
    exact ⟨_, ⟨⟨a + m * d, Finset.mem_coe.1 (hP (mem m hm))⟩, mem m hm, rfl⟩, rfl⟩
  have sub : ((({dcol t a, dcol t (a + d), dcol t (a + 2 * d), dcol t (a + 3 * d)} :
      Finset ℕ)) : Set ℕ) ⊆ Fin.val '' (fcol n t '' {k | (k : ℕ) ∈ P}) := by
    intro y hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    have a0 := aux 0 (by norm_num)
    have a1 := aux 1 (by norm_num)
    have a2 := aux 2 (by norm_num)
    have a3 := aux 3 (by norm_num)
    rw [zero_mul, add_zero] at a0
    rw [one_mul] at a1
    rcases hy with hy | hy | hy | hy
    · rw [hy]; exact a0
    · rw [hy]; exact a1
    · rw [hy]; exact a2
    · rw [hy]; exact a3
  calc 3 ≤ ({dcol t a, dcol t (a + d), dcol t (a + 2 * d), dcol t (a + 3 * d)} :
        Finset ℕ).card := key
    _ = ((({dcol t a, dcol t (a + d), dcol t (a + 2 * d), dcol t (a + 3 * d)} :
        Finset ℕ)) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (Fin.val '' (fcol n t '' {k | (k : ℕ) ∈ P})).ncard :=
        Set.ncard_le_ncard sub (Set.toFinite _)
    _ ≤ (fcol n t '' {k | (k : ℕ) ∈ P}).ncard := Set.ncard_image_le (Set.toFinite _)

/-- The explicit upper bound: `n ^ (log 7 / log 19)`, where `log 7 / log 19 = 0.6608…`. -/
noncomputable def answer : ℕ → ℝ := fun n => (n : ℝ) ^ (Real.log 7 / Real.log 19)

theorem exponent_lt : Real.log 7 / Real.log 19 < 2 / 3 := by
  have h19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ h19]
  have h1 : Real.log ((7 : ℝ) ^ 3) < Real.log ((19 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

theorem seven_pow (m : ℕ) :
    (7 : ℝ) ^ m = ((19 : ℝ) ^ m) ^ (Real.log 7 / Real.log 19) := by
  have h7 : (19 : ℝ) ^ (Real.log 7 / Real.log 19) = 7 := by
    have := Real.rpow_logb (b := 19) (x := 7) (by norm_num) (by norm_num) (by norm_num)
    simpa [Real.logb] using this
  rw [← Real.rpow_natCast (19 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), h7, Real.rpow_natCast]

theorem solution :
    (fun n => (Erdos160.erdos_160.h n : ℝ)) =O[atTop] answer ∧
    answer =o[atTop] fun n => (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hα : 0 ≤ Real.log 7 / Real.log 19 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  constructor
  · apply IsBigO.of_bound 7
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have h1 : Erdos160.erdos_160.h n ≤ 7 ^ (Nat.log 19 n + 1) :=
      h_le n _ (Nat.lt_pow_succ_log_self (by norm_num) n)
    have h2 : (19 : ℝ) ^ (Nat.log 19 n) ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 19 hn0
    have h3 : (7 : ℝ) ^ (Nat.log 19 n) ≤ answer n := by
      rw [seven_pow]
      exact Real.rpow_le_rpow (by positivity) h2 hα
    have h4 : 0 ≤ answer n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h4]
    calc (Erdos160.erdos_160.h n : ℝ) ≤ ((7 ^ (Nat.log 19 n + 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = 7 * (7 : ℝ) ^ (Nat.log 19 n) := by push_cast; ring
      _ ≤ 7 * answer n := mul_le_mul_of_nonneg_left h3 (by norm_num)
  · have hpos : 0 < 2 / 3 - Real.log 7 / Real.log 19 := by linarith [exponent_lt]
    have ht := (tendsto_rpow_neg_atTop hpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [isLittleO_iff_tendsto']
    · refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      show (n : ℝ) ^ (-(2 / 3 - Real.log 7 / Real.log 19)) =
        (n : ℝ) ^ (Real.log 7 / Real.log 19) / (n : ℝ) ^ ((2 : ℝ) / 3)
      rw [← Real.rpow_sub hn']
      congr 1
      ring
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      exact absurd h0 (Real.rpow_pos_of_pos hn' _).ne'

end Swarm
