/-! ### The family

The square of order `n = n0 + 4 m` has cell `(r, c)` equal to `r + c + δ r c mod n`. In the first
`n0` rows `δ` is given by a finite table with `K` columns (`K` even), and to the right of the table
its last two columns are repeated. The remaining rows come in blocks of four; in odd columns
`δ = 2, 0, -2, 0` there, and `δ = 0` in even columns. -/

/-- The finite data of a family: number `n0` of head rows, width `K` of the table, the two places
`C1 < C2` where new columns are inserted, the table `D` of deltas (an empty row means zeros),
the four base transversals `T` (column in each row), and rows and columns of the special entries. -/
structure Data where
  n0 : ℕ
  K : ℕ
  C1 : ℕ
  C2 : ℕ
  D : List (List ℤ)
  T : List (List ℕ)
  R : List ℕ
  C : List ℕ

/-- Position in the table that column `c` refers to. -/
def Data.col (d : Data) (c : ℕ) : ℕ := if c < d.K then c else d.K - 2 + c % 2

/-- Delta in the head rows. -/
def Data.hd (d : Data) (r c : ℕ) : ℤ := (d.D.getD r []).getD (d.col c) 0

/-- Delta in the block rows; `q` is the row number counted from the first block row. -/
def bk (q c : ℕ) : ℤ :=
  if c % 2 = 1 then (if q % 4 = 0 then 2 else if q % 4 = 2 then -2 else 0) else 0

/-- Delta. -/
def Data.del (d : Data) (r c : ℕ) : ℤ := if r < d.n0 then d.hd r c else bk (r - d.n0) c

/-- Largest delta in row `r`. -/
def Data.ub (d : Data) (r : ℕ) : ℤ :=
  if r < d.n0 then (d.D.getD r []).foldl max 0 else if (r - d.n0) % 4 = 0 then 2 else 0

/-- Smallest delta in row `r`. -/
def Data.lb (d : Data) (r : ℕ) : ℤ :=
  if r < d.n0 then (d.D.getD r []).foldl min 0 else if (r - d.n0) % 4 = 2 then -2 else 0

/-- Column of the base transversal `j` in row `r`. -/
def Data.t (d : Data) (j r : ℕ) : ℕ := (d.T.getD j []).getD r 0

/-- Lifted symbol of the base transversal `j` in row `r`. -/
def Data.u (d : Data) (j r : ℕ) : ℤ :=
  r + d.t j r + d.hd r (d.t j r) + if d.t j r < d.C1 then (d.n0 : ℤ) else 0

/-- Column in row `r` of the extended transversal `j`. -/
def Data.sig (d : Data) (m j r : ℕ) : ℕ :=
  if r < d.n0 then
    d.t j r + (if d.C1 ≤ d.t j r then 2 * m else 0) + (if d.C2 ≤ d.t j r then 2 * m else 0)
  else
    (if (r - d.n0) % 2 = 0 then
      (if j = 3 then d.C2 + 2 * m + (d.C2 + (r - d.n0) % 4 / 2 + 1) % 2
        else d.C1 + (d.C1 + (r - d.n0) % 4 / 2 + 1) % 2)
      else (if j = 3 then d.C1 else d.C2 + 2 * m) + (if (r - d.n0) % 4 = 1 then 1 else 0))
    + 2 * (m - 1 - (r - d.n0) / 4)

/-- The finitely many facts about the data that are checked by computation. -/
structure Data.Good (d : Data) : Prop where
  b0 : d.K % 2 = 0 ∧ 2 ≤ d.K ∧ d.K + 6 ≤ d.n0 ∧ d.C1 < d.C2 ∧ d.C2 < d.n0 ∧ 28 ≤ d.n0 ∧
    d.n0 % 2 = 0 ∧ d.C2 = d.C1 + d.n0 / 2
  gen : ∀ r < d.n0, d.hd r d.K = 0 ∧
    (d.hd r (d.K + 1) = 0 ∨ d.hd r (d.K + 1) = 2 ∨ d.hd r (d.K + 1) = -2)
  bd : ∀ r < d.n0, ∀ c < d.K, d.lb r ≤ d.hd r c ∧ d.hd r c ≤ d.ub r ∧
    -3 ≤ d.hd r c ∧ d.hd r c ≤ 3
  row : ∀ r < d.n0, ∀ c < d.K + 8, ∀ c' < d.K + 8, (c : ℤ) + d.hd r c = c' + d.hd r c' → c = c'
  wrap : ∀ r < d.n0, ∀ c < 7, ∀ e < 7, e ≠ 0 → d.hd r (d.K + e % 2) - e ≠ c + d.hd r c
  colr : ∀ c < d.K, ∀ r < d.n0, 0 ≤ r + d.hd r c ∧ r + d.hd r c < d.n0 ∧
    ∀ r' < d.n0, (r : ℤ) + d.hd r c = r' + d.hd r' c → r = r'
  su : ∑ r ∈ Finset.range d.n0, d.ub r = (d.n0 / 2 : ℕ) + 1
  sl : -((d.n0 / 2 : ℕ) : ℤ) < ∑ r ∈ Finset.range d.n0, d.lb r
  sR : ∀ i < 3, d.R.getD i 0 < d.n0 ∧ ∀ i' < 3, d.R.getD i 0 = d.R.getD i' 0 → i = i'
  sC : ∀ i < 3, d.C.getD i 0 + 2 < d.K ∧
    ∀ c < d.K, d.hd (d.R.getD i 0) c = d.ub (d.R.getD i 0) → c = d.C.getD i 0
  tr : ∀ j < 4, ∀ r < d.n0, d.t j r < d.n0 ∧ d.C2 ≤ d.u j r ∧ d.u j r < d.C2 + d.n0 ∧
    ((d.C1 ≤ d.t j r ∧ d.t j r < d.C2) ↔ d.u j r < d.C1 + d.n0) ∧
    (∀ r' < d.n0, d.t j r = d.t j r' → r = r') ∧ (∀ r' < d.n0, d.u j r = d.u j r' → r = r')
  per : ∀ j < 4, ∀ r < d.n0, d.C1 ≤ d.t j r →
    ∀ c < d.K + 2, d.t j r ≤ c → c % 2 = d.t j r % 2 → d.hd r c = d.hd r (d.t j r)
  ne : ∀ r < d.n0, ¬ (d.t 0 r = d.t 1 r ∧ d.t 0 r = d.t 2 r ∧ d.t 0 r = d.t 3 r)

variable {d : Data}

theorem hd_red (g : d.Good) (r c : ℕ) (hc : d.K ≤ c) : d.hd r c = d.hd r (d.K + c % 2) := by
  have h : d.col c = d.col (d.K + c % 2) := by
    have := g.b0
    unfold Data.col
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  unfold Data.hd
  rw [h]

theorem hd_col (g : d.Good) (r c : ℕ) : ∃ c' < d.K, d.hd r c = d.hd r c' ∧
    (∀ r', d.hd r' c = d.hd r' c') ∧ (c < d.K ∧ c' = c ∨ d.K ≤ c ∧ d.K ≤ c' + 2) := by
  have := g.b0
  have h : ∀ r', d.hd r' c = d.hd r' (d.col c) := by
    intro r'
    have : d.col (d.col c) = d.col c := by unfold Data.col; split_ifs <;> omega
    unfold Data.hd
    rw [this]
  refine ⟨d.col c, ?_, h r, h, ?_⟩
  · unfold Data.col; split_ifs <;> omega
  · unfold Data.col; split_ifs <;> omega

theorem hd_even (g : d.Good) (r c : ℕ) (hr : r < d.n0) (hc : d.K ≤ c) :
    c % 2 = 0 ∧ d.hd r c = 0 ∨
    c % 2 = 1 ∧ (d.hd r c = 0 ∨ d.hd r c = 2 ∨ d.hd r c = -2) := by
  have h := hd_red g r c hc
  have g1 := g.gen r hr
  rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;> rw [h2] at h
  · left; exact ⟨h2, by rw [h]; exact g1.1⟩
  · right; refine ⟨h2, ?_⟩; rw [h]; exact g1.2

theorem hd_bd (g : d.Good) (r c : ℕ) (hr : r < d.n0) : d.lb r ≤ d.hd r c ∧ d.hd r c ≤ d.ub r ∧
    -3 ≤ d.hd r c ∧ d.hd r c ≤ 3 := by
  obtain ⟨c', h1, h2, -⟩ := hd_col g r c
  rw [h2]; exact g.bd r hr c' h1

/-- A multiple of `n` that is smaller than `2 n` in absolute value. -/
theorem dvd_small (n x : ℤ) (h : n ∣ x) (h1 : x < 2 * n) (h2 : -(2 * n) < x) :
    x = 0 ∨ x = n ∨ x = -n := by
  obtain ⟨k, rfl⟩ := h
  have hn : 0 < n := by linarith
  have a1 : k < 2 := by
    by_contra hk; push Not at hk; nlinarith
  have a2 : -2 < k := by
    by_contra hk; push Not at hk; nlinarith
  have : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases this with rfl | rfl | rfl <;> simp

theorem row_le (g : d.Good) (m r c c' : ℕ) (hr : r < d.n0) (hc : c < d.n0 + 4 * m)
    (hc' : c' < d.n0 + 4 * m) (h : ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (c + d.hd r c) - (c' + d.hd r c')) :
    c = c' := by
  have g0 := g.b0
  have b1 := (hd_bd g r c hr).2.2
  have b2 := (hd_bd g r c' hr).2.2
  have wr : ∀ a b : ℕ, a < d.n0 + 4 * m → b < d.n0 + 4 * m →
      (a : ℤ) + d.hd r a = b + d.hd r b + (d.n0 + 4 * m : ℕ) → False := by
    intro a b ha hb hab
    have b1 := (hd_bd g r a hr).2.2
    have b2 := (hd_bd g r b hr).2.2
    have h1 := hd_red g r a (by omega)
    obtain ⟨e, he⟩ : ∃ e, a + e = d.n0 + 4 * m := ⟨d.n0 + 4 * m - a, by omega⟩
    have h2 : a % 2 = e % 2 := by omega
    rw [h2] at h1
    exact g.wrap r hr b (by omega) e (by omega) (by omega) (by omega)
  rcases dvd_small _ _ h (by push_cast; omega) (by push_cast; omega) with h | h | h
  · by_cases h1 : c < d.K + 8 ∧ c' < d.K + 8
    · exact g.row r hr c h1.1 c' h1.2 (by omega)
    · have e1 := hd_even g r c hr (by omega)
      have e2 := hd_even g r c' hr (by omega)
      have a1 := hd_red g r c (by omega)
      have a2 := hd_red g r c' (by omega)
      have h3 : c % 2 = c' % 2 := by omega
      rw [h3, ← a2] at a1
      omega
  · exact (wr c c' hc hc' (by omega)).elim
  · exact (wr c' c hc' hc (by omega)).elim

theorem row_bk (n q c c' : ℕ) (hn : 28 ≤ n) (hn2 : n % 2 = 0) (hc : c < n) (hc' : c' < n)
    (h : (n : ℤ) ∣ (c + bk q c) - (c' + bk q c')) : c = c' := by
  have b : ∀ x, x % 2 = 0 ∧ bk q x = 0 ∨ x % 2 = 1 ∧ bk q x = bk q 1 := by
    intro x
    unfold bk
    split_ifs <;> omega
  have b3 : bk q 1 = 0 ∨ bk q 1 = 2 ∨ bk q 1 = -2 := by
    unfold bk; split_ifs <;> omega
  have b1 := b c
  have b2 := b c'
  rcases dvd_small _ _ h (by omega) (by omega) with h | h | h <;> omega

theorem bk_row (q c : ℕ) (n0 : ℕ) : ∃ x : ℕ, (q : ℤ) + bk q c = x ∧ x / 4 = q / 4 ∧
    ∀ q', (q' : ℤ) + bk q' c = x → q' = q := by
  have b : ∀ q, c % 2 = 1 ∧ (q % 4 = 0 ∧ bk q c = 2 ∨ q % 4 = 1 ∧ bk q c = 0 ∨
      q % 4 = 2 ∧ bk q c = -2 ∨ q % 4 = 3 ∧ bk q c = 0) ∨ c % 2 = 0 ∧ bk q c = 0 := by
    intro q; unfold bk; split_ifs <;> omega
  have b1 := b q
  refine ⟨((q : ℤ) + bk q c).toNat, by omega, by omega, ?_⟩
  intro q' h
  have b2 := b q'
  omega

theorem col_inj (g : d.Good) (m c r r' : ℕ) (hr : r < d.n0 + 4 * m) (hr' : r' < d.n0 + 4 * m)
    (h : ((d.n0 + 4 * m : ℕ) : ℤ) ∣ (r + d.del r c) - (r' + d.del r' c)) : r = r' := by
  have key : ∀ r < d.n0 + 4 * m, 0 ≤ (r : ℤ) + d.del r c ∧ (r : ℤ) + d.del r c < d.n0 + 4 * m ∧
      (r < d.n0 ↔ (r : ℤ) + d.del r c < d.n0) := by
    intro r hr
    unfold Data.del
    split_ifs with h1
    · obtain ⟨c', h2, h3, -⟩ := hd_col g r c
      have := g.colr c' h2 r h1
      rw [h3]; omega
    · obtain ⟨x, h2, h3, -⟩ := bk_row (r - d.n0) c 0
      omega
  have k1 := key r hr
  have k2 := key r' hr'
  have h0 : (r : ℤ) + d.del r c = r' + d.del r' c := by
    rcases dvd_small _ _ h (by push_cast; omega) (by push_cast; omega) with h | h | h <;>
      push_cast at h <;> omega
  unfold Data.del at h0 k1 k2
  by_cases h1 : r < d.n0
  · have h2 : r' < d.n0 := by unfold Data.del at key; rw [if_pos h1] at h0 k1; omega
    rw [if_pos h1, if_pos h2] at h0
    obtain ⟨c', h3, -, h4, -⟩ := hd_col g r c
    rw [h4 r, h4 r'] at h0
    exact (g.colr c' h3 r h1).2.2 r' h2 h0
  · have h2 : ¬ r' < d.n0 := by rw [if_neg h1] at h0 k1; omega
    rw [if_neg h1, if_neg h2] at h0
    obtain ⟨x, h3, -, h4⟩ := bk_row (r' - d.n0) c 0
    have := h4 (r - d.n0) (by omega)
    omega

theorem sum_ub (g : d.Good) (m : ℕ) :
    ∑ r ∈ Finset.range (d.n0 + 4 * m), d.ub r = (d.n0 / 2 + 2 * m : ℕ) + 1 := by
  induction m with
  | zero => simpa using g.su
  | succ m ih =>
    have e : d.n0 + 4 * (m + 1) = d.n0 + 4 * m + 1 + 1 + 1 + 1 := by ring
    have a : ∀ i < 4, d.ub (d.n0 + 4 * m + i) = if i = 0 then 2 else 0 := by
      intro i hi
      unfold Data.ub
      rw [if_neg (by omega)]
      split_ifs <;> omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have a0 := a 0 (by omega)
    have a1 := a 1 (by omega)
    have a2 := a 2 (by omega)
    have a3 := a 3 (by omega)
    simp only [add_zero, add_assoc, Nat.reduceAdd] at a0 a1 a2 a3 ⊢
    rw [a0, a1, a2, a3]
    push_cast
    simp
    ring

theorem sum_lb (g : d.Good) (m : ℕ) :
    -((d.n0 / 2 + 2 * m : ℕ) : ℤ) < ∑ r ∈ Finset.range (d.n0 + 4 * m), d.lb r := by
  induction m with
  | zero => simpa using g.sl
  | succ m ih =>
    have e : d.n0 + 4 * (m + 1) = d.n0 + 4 * m + 1 + 1 + 1 + 1 := by ring
    have a : ∀ i < 4, d.lb (d.n0 + 4 * m + i) = if i = 2 then -2 else 0 := by
      intro i hi
      unfold Data.lb
      rw [if_neg (by omega)]
      split_ifs <;> omega
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have a0 := a 0 (by omega)
    have a1 := a 1 (by omega)
    have a2 := a 2 (by omega)
    have a3 := a 3 (by omega)
    simp only [add_zero, add_assoc, Nat.reduceAdd] at a0 a1 a2 a3 ih ⊢
    rw [a0, a1, a2, a3]
    push_cast at ih ⊢
    simp
    linarith

/-- The data of the extended transversals in the head rows. -/
theorem sig_head (g : d.Good) (m j r : ℕ) (hj : j < 4) (hr : r < d.n0) :
    d.del r (d.sig m j r) = d.hd r (d.t j r) := by
  have g0 := g.b0
  unfold Data.del
  rw [if_pos hr]
  have hs : d.t j r ≤ d.sig m j r ∧ d.sig m j r % 2 = d.t j r % 2 ∧
      (d.t j r < d.C1 → d.sig m j r = d.t j r) := by
    unfold Data.sig
    rw [if_pos hr]
    split_ifs <;> omega
  obtain ⟨h1, h2, h3⟩ := hs
  by_cases h4 : d.t j r < d.C1
  · rw [h3 h4]
  · by_cases h5 : d.sig m j r < d.K
    · exact g.per j hj r hr (by omega) _ (by omega) h1 h2
    · by_cases h6 : d.t j r < d.K
      · rw [hd_red g r _ (by omega)]
        exact g.per j hj r hr (by omega) _ (by omega) (by omega) (by omega)
      · rw [hd_red g r _ (by omega), hd_red g r (d.t j r) (by omega), h2]

/-- Lifted symbols of the extended transversals. -/
theorem sig_lift (g : d.Good) (m j r : ℕ) (hj : j < 4) (hr : r < d.n0 + 4 * m) :
    d.sig m j r < d.n0 + 4 * m ∧ ∃ w : ℤ, ((d.n0 + 4 * m : ℕ) : ℤ) ∣
      w - (r + d.sig m j r + d.del r (d.sig m j r)) ∧
      d.C2 ≤ w ∧ w < d.C2 + d.n0 + 4 * m ∧
      (r < d.n0 → w = d.u j r + (if d.u j r < d.C1 + d.n0 then 2 * (m : ℤ) else 4 * m)) ∧
      (d.n0 ≤ r → ∃ i k : ℕ, r = d.n0 + 4 * i + k ∧ i < m ∧ k < 4 ∧
        ((j ≠ 3 ∧ k % 2 = 0 ∨ j = 3 ∧ k % 2 = 1) ∧ w = d.C1 + d.n0 + 2 * m + 2 * i + 2 +
            (if j = 3 then (if k = 1 then 0 else 1) - (2 : ℤ) + (0 : ℤ)
              else (if k = 0 then (d.C1 + 1) % 2 else (d.C1 % 2 : ℤ)) - 0) - (if j = 3 then 0 else 0)
          ∨ (j ≠ 3 ∧ k % 2 = 1 ∨ j = 3 ∧ k % 2 = 0) ∧ True)) := by
  sorry
