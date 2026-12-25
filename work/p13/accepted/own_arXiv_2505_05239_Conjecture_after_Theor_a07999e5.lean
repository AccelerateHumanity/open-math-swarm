import Mathlib

namespace Swarm

open Finset

/-- The Plotkin-based upper bound on the rate of linear `q`-ary `k`-hash codes
(Corollary 3, eq. (21) of arXiv:2505.05239):
`(1 + q/(q-1) * ∑_{i=1}^{k-2} (q-1)^i / (q-2)^{\underline i})⁻¹`,
where `(q-2)^{\underline i} = (q-2)(q-3)⋯(q-1-i)` is the falling factorial
(`Nat.descFactorial (q-2) i`). -/
noncomputable def plotkinBound (q k : ℕ) : ℝ :=
  (1 + ((q : ℝ) / ((q : ℝ) - 1)) *
    ∑ i ∈ Icc 1 (k - 2), ((q : ℝ) - 1) ^ i / ((q - 2).descFactorial i : ℝ))⁻¹

/-- The `j`-th term of the Körner–Marton bound (eq. (4) of arXiv:2505.05239), as a rate:
`q^{\underline{j+1}} / q^{j+1} * log_q ((q-j)/(k-j-1))`. The Körner–Marton rate bound is the
minimum of these terms over `0 ≤ j ≤ k-2`. -/
noncomputable def kmTerm (q k j : ℕ) : ℝ :=
  ((q.descFactorial (j + 1) : ℝ) / (q : ℝ) ^ (j + 1)) *
    Real.logb q (((q : ℝ) - j) / ((k : ℝ) - j - 1))

/-- The Körner–Marton rate bound `min_{0 ≤ j ≤ k-2} kmTerm q k j` (eq. (4) of arXiv:2505.05239),
for `k ≥ 2`. -/
noncomputable def kornerMartonBound (q k : ℕ) (hk : 2 ≤ k) : ℝ :=
  (range (k - 1)).inf' (by simp; omega) (fun j => kmTerm q k j)

/-- Conjecture after Theorem 4 (Section III) of Della Fiore–Dalai, "Bounds on k-hash distances
and rates of linear codes", arXiv:2505.05239: for every `k ≥ 3` and every prime power
`q ≥ 2k - 3`, the bound of Corollary 3 is strictly smaller than the Körner–Marton bound (4). -/
def Statement : Prop :=
  ∀ (k q : ℕ) (hk : 3 ≤ k), IsPrimePow q → 2 * k - 3 ≤ q →
    plotkinBound q k < kornerMartonBound q k (by omega)

/-- Auxiliary: `T_i = (q-1)^i / (q-2)^{\underline i}`, the summands of the Plotkin-based bound. -/
noncomputable def tt (q i : ℕ) : ℝ := ((q : ℝ) - 1) ^ i / ((q - 2).descFactorial i : ℝ)

lemma df_pos (q i : ℕ) (h : i ≤ q - 2) : (0 : ℝ) < ((q - 2).descFactorial i : ℝ) := by
  have : (q - 2).descFactorial i ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  exact_mod_cast Nat.pos_of_ne_zero this

lemma tt_pos (q i : ℕ) (hq : 3 ≤ q) (h : i ≤ q - 2) : 0 < tt q i := by
  have h1 := df_pos q i h
  have h2 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  unfold tt; positivity

lemma tt_zero (q : ℕ) : tt q 0 = 1 := by simp [tt]

lemma tt_succ (q i : ℕ) (hq : 3 ≤ q) (h : i + 1 ≤ q - 2) :
    tt q (i + 1) = tt q i * (((q : ℝ) - 1) / ((q : ℝ) - 2 - i)) := by
  have hc : ((q - 2 - i : ℕ) : ℝ) = (q : ℝ) - 2 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h1 := df_pos q i (by omega)
  have h2 : (0 : ℝ) < (q : ℝ) - 2 - i := by
    have : ((i + 3 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : i + 3 ≤ q)
    push_cast at this; linarith
  unfold tt
  rw [Nat.descFactorial_succ, pow_succ]
  push_cast
  rw [hc]
  field_simp

lemma tt_le_succ (q i : ℕ) (hq : 3 ≤ q) (h : i + 1 ≤ q - 2) : tt q i ≤ tt q (i + 1) := by
  rw [tt_succ q i hq h]
  have h0 := tt_pos q i hq (by omega)
  have h2 : (0 : ℝ) < (q : ℝ) - 2 - i := by
    have : ((i + 3 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : i + 3 ≤ q)
    push_cast at this; linarith
  have h3 : 1 ≤ ((q : ℝ) - 1) / ((q : ℝ) - 2 - i) := by
    rw [le_div_iff₀ h2]; have : (0:ℝ) ≤ i := by positivity
    linarith
  nlinarith

lemma tt_mono (q j d : ℕ) (hq : 3 ≤ q) (h : j + d ≤ q - 2) : tt q j ≤ tt q (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (by
      rw [← add_assoc]; exact tt_le_succ q (j + d) hq (by omega))

lemma sum_split (q k : ℕ) (hk : 3 ≤ k) :
    ∑ i ∈ range (k - 1), tt q i = 1 + ∑ i ∈ Icc 1 (k - 2), tt q i := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  rw [show n + 3 - 1 = (n + 1) + 1 by omega, Finset.sum_range_succ', tt_zero,
    show n + 3 - 2 = n + 1 by omega, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  rw [show n + 1 + 1 - 1 = n + 1 by omega]
  simp only [add_comm 1]
  ring

lemma inv_plotkin_gt (q k : ℕ) (hq : 3 ≤ q) (hk : 3 ≤ k) (hkq : k ≤ q) :
    ∑ i ∈ range (k - 1), tt q i < (plotkinBound q k)⁻¹ := by
  unfold plotkinBound
  rw [inv_inv, sum_split q k hk]
  have hS : 0 < ∑ i ∈ Icc 1 (k - 2), tt q i :=
    Finset.sum_pos (fun i hi => tt_pos q i hq (by simp at hi; omega)) ⟨1, by simp; omega⟩
  have hq1 : (1 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    rw [one_lt_div (by linarith)]; linarith
  have : ∑ i ∈ Icc 1 (k - 2), ((q : ℝ) - 1) ^ i / ((q - 2).descFactorial i : ℝ)
      = ∑ i ∈ Icc 1 (k - 2), tt q i := rfl
  rw [this]
  nlinarith

lemma quad_bern (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    1 + n * y + n * (n - 1) / 2 * y ^ 2 ≤ (1 + y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 + y) n]
    have hn : (0 : ℝ) ≤ n * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    have hy3 : 0 ≤ y ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : (0:ℝ) ≤ 1 + y), mul_nonneg hn hy3]

lemma seven_fourths (n : ℕ) (h : 3 ≤ n) : (n : ℝ) + 1 ≤ (7 / 4 : ℝ) ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]; push_cast
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

lemma pow_key (c : ℝ) (n : ℕ) (hn : 1 ≤ n) (hc : (n : ℝ) ≤ c) (hc2 : 2 ≤ c) :
    (2 * c + 1) ^ 2 ≤ ((c + n) / n) ^ (2 * n + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y := c / n with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hn0]; linarith
  have hcy : (c + n) / n = 1 + y := by rw [hy]; field_simp; ring
  have hny : (n : ℝ) * y = c := by rw [hy]; field_simp
  rw [hcy, pow_succ (1 + y) (2 * n)]
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp at hny
    rw [← hny]; simp
    nlinarith
  · have hq := quad_bern y (by linarith) n
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hb : 1 + 3 * c / 2 ≤ (1 + y) ^ n := by
      have : (n : ℝ) * (n - 1) / 2 * y ^ 2 = (n - 1) / 2 * c * y := by rw [← hny]; ring
      rw [this, hny] at hq
      have e1 : c ≤ c * y := by nlinarith
      have e2 : 0 ≤ ((n : ℝ) - 2) / 2 * (c * y) := by
        apply mul_nonneg; linarith; nlinarith
      have e3 : ((n : ℝ) - 1) / 2 * c * y = 1 / 2 * (c * y) + ((n : ℝ) - 2) / 2 * (c * y) := by ring
      linarith
    have hb2 : (1 + 3 * c / 2) ^ 2 ≤ ((1 + y) ^ n) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hb 2
    have e : (1 + y) ^ (2 * n) = ((1 + y) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e]
    have hsq : 0 ≤ ((1 + y) ^ n) ^ 2 := by positivity
    nlinarith

lemma logb_mul_ge {q y : ℝ} (hq : 1 < q) (hy : 0 < y) (a b : ℕ) (h : q ^ b ≤ y ^ a) :
    (b : ℝ) ≤ a * Real.logb q y := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlq]
  linarith


lemma j0_pow (n : ℕ) (q : ℝ) (hn : 2 ≤ n) (hq : 2 * (n : ℝ) - 1 ≤ q) (h2 : n = 2 → 4 ≤ q)
    (h3 : n = 3 → 6 ≤ q) : q ≤ (q / n) ^ n := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with h | h | h
  · subst h; have := h2 rfl; push_cast; nlinarith
  · subst h; have := h3 rfl; push_cast
    have e : (q / 3) ^ 3 = q * (q ^ 2 / 27) := by ring
    rw [e]; nlinarith
  · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h
    have hqn : (7 / 4 : ℝ) ≤ q / n := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h1 := seven_fourths (n - 1) (by omega)
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at h1
    have h2' : (7 / 4 : ℝ) ^ (n - 1) ≤ (q / n) ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hqn _
    have e : (q / n) ^ n = (q / n) ^ (n - 1) * (q / n) := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    have hqpos : 0 ≤ q / n := by linarith
    have : (n : ℝ) * (q / n) = q := by field_simp
    nlinarith

lemma km_zero (q k : ℕ) (hq : 1 ≤ q) : kmTerm q k 0 = Real.logb q ((q : ℝ) / ((k : ℝ) - 1)) := by
  have : (q : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ q := by exact_mod_cast hq
                           linarith
  simp [kmTerm, this]

lemma km_succ (q k t : ℕ) (hq : 3 ≤ q) (ht : t ≤ q - 2) :
    kmTerm q k (t + 1) = ((q : ℝ) - 1) ^ (t + 1) / (q : ℝ) ^ (t + 1) / tt q t *
      Real.logb q (((q : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have hd : (p + 2).descFactorial (t + 1 + 1) = (p + 2) * ((p + 1) * p.descFactorial t) := by
    rw [show p + 2 = (p + 1) + 1 from rfl, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
  have hpos : (0 : ℝ) < (p.descFactorial t : ℝ) := by
    have := df_pos (p + 2) t ht; simpa using this
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  unfold kmTerm tt
  rw [hd]
  simp only [show p + 2 - 2 = p by omega]
  congr 1
  push_cast
  rw [show (p : ℝ) + 2 - 1 = (p : ℝ) + 1 by ring]
  field_simp
  ring

lemma case_zero (k q : ℕ) (hk : 3 ≤ k) (hq : 2 * k - 3 ≤ q) :
    plotkinBound q k < kmTerm q k 0 := by
  have hq3 : 3 ≤ q := by omega
  have hkq : k ≤ q := by omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkqR : (2 * k : ℝ) - 3 ≤ q := by
    have : ((2 * k - 3 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  have hSig := inv_plotkin_gt q k hq3 hk hkq
  set P := plotkinBound q k
  set SS := ∑ i ∈ range (k - 1), tt q i with hSSd
  have hSpos : 0 < SS := Finset.sum_pos (fun i hi => tt_pos q i hq3 (by simp at hi; omega))
    ⟨0, by simp; omega⟩
  have hP : 0 < P := inv_pos.mp (hSpos.trans hSig)
  have ht1 : tt q 1 = ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    rw [tt_succ q 0 hq3 (by omega), tt_zero]; simp
  have ht1' : 1 ≤ tt q 1 := by rw [ht1, le_div_iff₀ (by linarith)]; linarith
  have hsum : 1 + ((k : ℝ) - 2) * tt q 1 ≤ SS := by
    rw [hSSd, sum_split q k hk]
    have hc := Finset.card_nsmul_le_sum (Icc 1 (k - 2)) (tt q) (tt q 1) (fun i hi => by
      simp at hi
      have := tt_mono q 1 (i - 1) hq3 (by omega)
      rwa [show 1 + (i - 1) = i by omega] at this)
    rw [Nat.card_Icc, nsmul_eq_mul] at hc
    have : ((k - 2 + 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [show k - 2 + 1 - 1 = k - 2 by omega, Nat.cast_sub (by omega)]; simp
    rw [this] at hc
    linarith
  rw [km_zero q k (by omega)]
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = Real.logb q ((q : ℝ) / ((k : ℝ) - 1)) := ⟨_, rfl⟩
  rw [← hℓd]
  have hq1 : (1 : ℝ) < q := by linarith
  have hx : (1 : ℝ) < (q : ℝ) / ((k : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; have : (k : ℝ) ≤ q := by exact_mod_cast hkq
    linarith
  have hℓ : 0 < ℓ := by rw [hℓd]; exact Real.logb_pos hq1 hx
  have key : 1 ≤ ℓ * (1 + ((k : ℝ) - 2) * tt q 1) := by
    rcases (by omega : (q = 3 ∧ k = 3) ∨ (q = 5 ∧ k = 4) ∨ ¬ ((q = 3 ∧ k = 3) ∨ (q = 5 ∧ k = 4)))
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hne
    · rw [ht1]
      have := logb_mul_ge (y := (((3:ℕ):ℝ) / (((3:ℕ):ℝ) - 1))) hq1 (by norm_num) 3 1 (by norm_num)
      rw [← hℓd] at this
      norm_num at this ⊢; linarith
    · rw [ht1]
      have := logb_mul_ge (y := (((5:ℕ):ℝ) / (((4:ℕ):ℝ) - 1))) hq1 (by norm_num) 11 3 (by norm_num)
      rw [← hℓd] at this
      norm_num at this ⊢; linarith
    · have hp := j0_pow (k - 1) (q : ℝ) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        (by intro h; have : 4 ≤ q := by omega
            exact_mod_cast this)
        (by intro h; have : 6 ≤ q := by omega
            exact_mod_cast this)
      have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hc] at hp
      have := logb_mul_ge (y := (q : ℝ) / ((k : ℝ) - 1)) hq1 (by linarith) (k - 1) 1
        (by rw [pow_one]; exact hp)
      rw [← hℓd, hc, Nat.cast_one] at this
      nlinarith [mul_le_mul_of_nonneg_left ht1' hℓ.le]
  have hkm : 0 < ℓ := hℓ
  have h1 : 1 < ℓ * P⁻¹ := by
    calc (1 : ℝ) ≤ ℓ * (1 + ((k : ℝ) - 2) * tt q 1) := key
      _ ≤ ℓ * SS := by gcongr
      _ < ℓ * P⁻¹ := by gcongr
  rw [← div_eq_mul_inv, one_lt_div hP] at h1
  exact h1

lemma case_succ (k q t : ℕ) (hk : 3 ≤ k) (hq : 2 * k - 3 ≤ q) (ht : t + 1 < k - 1) :
    plotkinBound q k < kmTerm q k (t + 1) := by
  have hq3 : 3 ≤ q := by omega
  have hkq : k ≤ q := by omega
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hkqR : (2 * k : ℝ) - 3 ≤ q := by
    have : ((2 * k - 3 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  have htk : ((t : ℝ) + 3) ≤ k := by
    have : ((t + 3 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : t + 3 ≤ k)
    push_cast at this; linarith
  have hSig := inv_plotkin_gt q k hq3 hk hkq
  set P := plotkinBound q k
  set SS := ∑ i ∈ range (k - 1), tt q i with hSSd
  have hSpos : 0 < SS := Finset.sum_pos (fun i hi => tt_pos q i hq3 (by simp at hi; omega))
    ⟨0, by simp; omega⟩
  have hP : 0 < P := inv_pos.mp (hSpos.trans hSig)
  have hA : 0 < tt q t := tt_pos q t hq3 (by omega)
  have hB := tt_succ q t hq3 (by omega)
  have hsum : tt q t + ((k : ℝ) - t - 2) * tt q (t + 1) ≤ SS := by
    have hsub : insert t (Ico (t + 1) (k - 1)) ⊆ range (k - 1) := by
      intro i hi; simp at hi ⊢; omega
    have h1 : ∑ i ∈ insert t (Ico (t + 1) (k - 1)), tt q i ≤ SS :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i hi _ => (tt_pos q i hq3 (by simp at hi; omega)).le)
    rw [Finset.sum_insert (by simp)] at h1
    have hc := Finset.card_nsmul_le_sum (Ico (t + 1) (k - 1)) (tt q) (tt q (t + 1)) (fun i hi => by
      simp at hi
      have := tt_mono q (t + 1) (i - (t + 1)) hq3 (by omega)
      rwa [show t + 1 + (i - (t + 1)) = i by omega] at this)
    rw [Nat.card_Ico, nsmul_eq_mul] at hc
    have : ((k - 1 - (t + 1) : ℕ) : ℝ) = (k : ℝ) - t - 2 := by
      rw [show k - 1 - (t + 1) = k - (t + 2) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at hc
    linarith
  rw [km_succ q k t hq3 (by omega)]
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ =
      Real.logb q (((q : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1)) := ⟨_, rfl⟩
  rw [← hℓd]
  have hq1 : (1 : ℝ) < q := by linarith
  have hm : (1 : ℝ) ≤ (k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hx : (1 : ℝ) < ((q : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; push_cast; linarith
  have hℓ : 0 < ℓ := by rw [hℓd]; exact Real.logb_pos hq1 hx
  -- Bernoulli
  set r := ((q : ℝ) - 1) ^ (t + 1) / (q : ℝ) ^ (t + 1) with hr
  have hrb : 1 - ((t : ℝ) + 1) / q ≤ r := by
    have h := one_add_mul_le_pow (a := -1 / (q : ℝ)) (by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]; linarith) (t + 1)
    have e : r = (1 + -1 / (q : ℝ)) ^ (t + 1) := by
      rw [hr, ← div_pow]; congr 1; field_simp; ring
    rw [e]; push_cast at h; convert h using 1; ring
  set s := 1 - ((t : ℝ) + 1) / q with hs
  have hs2 : 1 / 2 < s := by
    rw [hs]; have : ((t : ℝ) + 1) / q < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  set F := ((q : ℝ) - 1) / ((q : ℝ) - 2 - t) with hF
  have hd : (0 : ℝ) < (q : ℝ) - 2 - t := by linarith
  have hsF : 1 ≤ s * F := by
    rw [hs, hF]
    rw [show (1 - ((t : ℝ) + 1) / q) * (((q : ℝ) - 1) / ((q : ℝ) - 2 - t))
        = ((q - t - 1) * (q - 1)) / (q * (q - 2 - t)) by field_simp <;> ring]
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hF0 : 0 ≤ F := by rw [hF]; apply div_nonneg <;> linarith
  set mR := (k : ℝ) - t - 2 with hmR
  have hmR1 : 1 ≤ mR := by rw [hmR]; linarith
  -- km * Σ ≥ ℓ * (s + mR)
  have hlow : ℓ * (s + mR) ≤ r / tt q t * ℓ * SS := by
    have e1 : r / tt q t * ℓ * (tt q t + mR * tt q (t + 1)) = ℓ * (r * (1 + mR * F)) := by
      rw [hB]; field_simp
    have h2 : r / tt q t * ℓ * (tt q t + mR * tt q (t + 1)) ≤ r / tt q t * ℓ * SS := by
      have : 0 ≤ r / tt q t * ℓ := by
        have : 0 ≤ r := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left hsum this
    have h3 : s + mR ≤ r * (1 + mR * F) := by
      have : s * (1 + mR * F) ≤ r * (1 + mR * F) :=
        mul_le_mul_of_nonneg_right hrb (by positivity)
      nlinarith
    have h4 : ℓ * (s + mR) ≤ ℓ * (r * (1 + mR * F)) := mul_le_mul_of_nonneg_left h3 hℓ.le
    linarith
  have key : 1 ≤ ℓ * (s + mR) := by
    rcases (by omega : q = k ∨ k < q) with hqk | hqk
    · -- then q = k = 3, t = 0
      have hk3 : k = 3 := by omega
      have hq3' : q = 3 := by omega
      have ht0 : t = 0 := by omega
      subst hk3 hq3' ht0
      have := logb_mul_ge (y := ((((3:ℕ):ℝ) - ((0 + 1 : ℕ) : ℝ)) / (((3:ℕ):ℝ) - ((0 + 1 : ℕ) : ℝ) - 1)))
        hq1 (by norm_num) 5 3 (by norm_num)
      rw [← hℓd] at this
      norm_num [hs, hmR] at this ⊢
      linarith
    · -- general case, c = q - k + 1 ≥ 2
      have hkq' : (k : ℝ) + 1 ≤ q := by exact_mod_cast hqk
      set n := k - (t + 2) with hn
      have hnR : (n : ℝ) = mR := by
        rw [hn, Nat.cast_sub (by omega), hmR]; push_cast; ring
      have hp := pow_key ((q : ℝ) - k + 1) n (by omega) (by rw [hnR, hmR]; linarith)
        (by linarith)
      have hxe : ((q : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1)
          = ((q : ℝ) - k + 1 + n) / n := by
        rw [hnR, hmR]; push_cast; ring_nf
      have hq2 : (q : ℝ) ^ 2 ≤ (2 * ((q : ℝ) - k + 1) + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have := logb_mul_ge (y := ((q : ℝ) - ((t + 1 : ℕ) : ℝ)) / ((k : ℝ) - ((t + 1 : ℕ) : ℝ) - 1))
        hq1 (by linarith) (2 * n + 1) 2 (by rw [← hxe] at hp; linarith)
      rw [← hℓd] at this
      push_cast at this
      rw [hnR] at this
      nlinarith
  have h1 : 1 < r / tt q t * ℓ * P⁻¹ := by
    have hpos : 0 < r / tt q t * ℓ := by
      have : 0 < r := by linarith
      positivity
    calc (1 : ℝ) ≤ r / tt q t * ℓ * SS := key.trans hlow
      _ < r / tt q t * ℓ * P⁻¹ := by gcongr
  rw [← div_eq_mul_inv, one_lt_div hP] at h1
  exact h1



theorem solution : Statement := by
  intro k q hk _ hq
  rw [kornerMartonBound, Finset.lt_inf'_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  rcases j with _ | t
  · exact case_zero k q hk hq
  · exact case_succ k q t hk hq hj

end Swarm
