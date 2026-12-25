
/-! ### The finitely many remaining `n`: exact rational test points -/

/-- One step of the Eulerian recurrence on lists. -/
def stepAux (m : ℕ) : ℕ → ℤ → List ℤ → List ℤ
  | k, prev, [] => [(m + 1 - k) * prev]
  | k, prev, c :: L => ((k + 2) * c + (m + 1 - k) * prev) :: stepAux m (k + 1) c L

/-- The Eulerian numbers `E m 1, ..., E m m`. -/
def tl : ℕ → List ℤ
  | 0 => []
  | m + 1 => stepAux m 0 1 (tl m)

lemma stepAux_spec (m : ℕ) (L : List ℤ) : ∀ (k : ℕ) (prev : ℤ), prev = E m k →
    (∀ i, L.getD i 0 = E m (k + 1 + i)) →
    ∀ i, (stepAux m k prev L).getD i 0 = E (m + 1) (k + 1 + i) := by
  induction L with
  | nil =>
    intro k prev hp hL i
    have h0 : ∀ i, E m (k + 1 + i) = 0 := fun i => by simpa using (hL i).symm
    rcases i with _ | i
    · have := h0 0
      simp only [add_zero] at this
      simp [stepAux, E_succ, this, hp]
    · have h1 := h0 i
      have h2 := h0 (i + 1)
      rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by ring] at h2 ⊢
      rw [E_succ, h1, h2]; simp [stepAux]
  | cons c L ih =>
    intro k prev hp hL i
    have hc : c = E m (k + 1) := by simpa using hL 0
    rcases i with _ | i
    · simp [stepAux, E_succ, hp, hc]
    · have := ih (k + 1) c hc (fun i => by
        have := hL (i + 1)
        rw [show k + 1 + 1 + i = k + 1 + (i + 1) by ring]; simpa using this) i
      rw [show k + 1 + (i + 1) = k + 1 + 1 + i by ring]
      simpa [stepAux] using this

lemma tl_spec (m : ℕ) : ∀ i, (tl m).getD i 0 = E m (0 + 1 + i) := by
  induction m with
  | zero => intro i; rw [show 0 + 1 + i = i + 1 by ring]; simp [tl, E]
  | succ m ih => exact stepAux_spec m (tl m) 0 1 (E_zero m).symm ih

lemma row_spec (m : ℕ) : ∀ i, (1 :: tl m).getD i 0 = E m i := by
  intro i
  rcases i with _ | i
  · simp [E_zero]
  · have := tl_spec m i
    rw [show 0 + 1 + i = i + 1 by ring] at this
    simpa using this

/-- Horner's scheme at `-a/b`, returning numerator and denominator. -/
def horner (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: L => let r := horner a b L; (c * (r.2 * b) - a * r.1, r.2 * b)

lemma horner_pos (a b : ℤ) (hb : 0 < b) (L : List ℤ) : 0 < (horner a b L).2 := by
  induction L with
  | nil => simp [horner]
  | cons c L ih => simp only [horner]; positivity

lemma horner_spec (a b : ℤ) (hb : 0 < b) (L : List ℤ) : ∀ N, L.length ≤ N →
    ∑ i ∈ Finset.range N, ((L.getD i 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ i
      = ((horner a b L).1 : ℝ) / (horner a b L).2 := by
  induction L with
  | nil => intro N _; simp [horner]
  | cons c L ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    have h := ih N (by simpa using hN)
    have h2 : ∑ i ∈ Finset.range N, (((c :: L).getD (i + 1) 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ (i + 1)
        = -((a : ℝ) / b) * (((horner a b L).1 : ℝ) / (horner a b L).2) := by
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, pow_succ]; ring
    rw [h2]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hq : ((horner a b L).2 : ℝ) ≠ 0 := by exact_mod_cast (horner_pos a b hb L).ne'
    simp only [horner, List.getD_cons_zero, pow_zero, mul_one]
    push_cast
    field_simp
    ring

lemma stepAux_length (m : ℕ) (L : List ℤ) : ∀ k prev, (stepAux m k prev L).length = L.length + 1 := by
  induction L with
  | nil => intro k prev; rfl
  | cons c L ih => intro k prev; simp [stepAux, ih]

lemma tl_length (m : ℕ) : (tl m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tl, stepAux_length, ih]

/-- Exact test at one point `x = a/b`. -/
def test (m : ℕ) (L : List ℤ) (s : ℤ) (p : ℤ × ℤ) : Bool :=
  let r := horner p.1 p.2 L
  decide (0 < p.1) && decide (p.1 < p.2) && decide ((p.1 + p.2) ^ m * r.2 < s * r.1 * p.2 ^ m)

lemma test_spec (m : ℕ) (s : ℤ) (p : ℤ × ℤ) (h : test m (1 :: tl m) s p = true) :
    0 < (p.1 : ℝ) / p.2 ∧ (p.1 : ℝ) / p.2 < 1 ∧ 0 < (p.2 : ℝ) ∧
      (1 + (p.1 : ℝ) / p.2) ^ m < s * (A (m + 1)).eval (-((p.1 : ℝ) / p.2)) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb : 0 < p.2 := h1.trans h2
  have h1' : (0 : ℝ) < p.1 := by exact_mod_cast h1
  have hb' : (0 : ℝ) < p.2 := by exact_mod_cast hb
  have h2' : (p.1 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨by positivity, by rwa [div_lt_one hb'], hb', ?_⟩
  have hs := horner_spec p.1 p.2 hb (1 :: tl m) (m + 1) (by simp [tl_length])
  simp only [row_spec] at hs
  rw [A_eval, hs]
  have hq : (0 : ℝ) < (horner p.1 p.2 (1 :: tl m)).2 := by exact_mod_cast horner_pos p.1 p.2 hb _
  have h3' : ((p.1 : ℝ) + p.2) ^ m * (horner p.1 p.2 (1 :: tl m)).2
      < s * (horner p.1 p.2 (1 :: tl m)).1 * (p.2 : ℝ) ^ m := by exact_mod_cast h3
  have e : 1 + (p.1 : ℝ) / p.2 = (p.1 + p.2) / p.2 := by field_simp; ring
  rw [e, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hq]
  exact h3'

def allTest (m : ℕ) (L : List ℤ) : ℤ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | s, p :: ps => test m L s p && allTest m L (-s) ps

def incr : List (ℤ × ℤ) → Bool
  | p :: q :: ps => decide (p.1 * q.2 < q.1 * p.2) && incr (q :: ps)
  | _ => true

lemma allTest_spec (m : ℕ) (L : List ℤ) (ps : List (ℤ × ℤ)) : ∀ s, allTest m L s ps = true →
    ∀ i < ps.length, test m L (s * (-1) ^ i) (ps.getD i 0) = true := by
  induction ps with
  | nil => intro s _ i hi; simp at hi
  | cons p ps ih =>
    intro s h i hi
    simp only [allTest, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (-s) h.2 i (by simpa using hi)
      rw [List.getD_cons_succ]
      convert this using 2
      rw [pow_succ]; ring

lemma incr_spec (ps : List (ℤ × ℤ)) : incr ps = true → ∀ i, i + 1 < ps.length →
    (ps.getD i 0).1 * (ps.getD (i + 1) 0).2 < (ps.getD (i + 1) 0).1 * (ps.getD i 0).2 := by
  induction ps with
  | nil => intro _ i hi; simp at hi
  | cons p ps ih =>
    intro h i hi
    rcases ps with _ | ⟨q, ps⟩
    · simp at hi
    · simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases i with _ | i
      · simpa using h.1
      · have := ih h.2 i (by simpa using hi)
        rw [List.getD_cons_succ, List.getD_cons_succ]; exact this

lemma good_of_check (m : ℕ) (ps : List (ℤ × ℤ)) (hl : m ≤ 2 * ps.length + 1)
    (h1 : allTest m (1 :: tl m) (-1) ps = true) (h2 : incr ps = true) : Good (m + 1) := by
  have key := allTest_spec m _ ps _ h1
  refine ⟨fun k => ((ps.getD (k - 2) 0).1 : ℝ) / (ps.getD (k - 2) 0).2, ?_, ?_⟩
  · intro k hk h
    obtain ⟨a1, a2, _, a4⟩ := test_spec m _ _ (key (k - 2) (by omega))
    refine ⟨a1, a2, ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at a4 ⊢
    refine a4.trans_le (le_of_eq ?_)
    rw [show l + 2 - 1 = l + 1 by omega]
    push_cast; ring
  · intro k hk h
    obtain ⟨_, _, b1, _⟩ := test_spec m _ _ (key (k - 2) (by omega))
    obtain ⟨_, _, b2, _⟩ := test_spec m _ _ (key (k + 1 - 2) (by omega))
    have := incr_spec ps h2 (k - 2) (by omega)
    simp only
    rw [div_lt_div_iff₀ b1 b2]
    rw [show k + 1 - 2 = k - 2 + 1 by omega]
    exact_mod_cast this

/-- Test points for `6 ≤ n ≤ 44`. -/
def table : ℕ → List (ℤ × ℤ)
  | 6 => [(1, 12), (1, 2)]
  | 7 => [(1, 23), (1, 3), (16, 17)]
  | 8 => [(1, 42), (1, 6), (1, 2)]
  | 9 => [(1, 75), (1, 9), (1, 3), (16, 17)]
  | 10 => [(1, 132), (1, 15), (1, 4), (1, 2)]
  | 11 => [(1, 230), (1, 23), (1, 6), (1, 2), (16, 17)]
  | 12 => [(1, 397), (1, 34), (1, 8), (1, 3), (2, 3)]
  | 13 => [(1, 681), (1, 51), (1, 12), (1, 4), (1, 2), (16, 17)]
  | 14 => [(1, 1159), (1, 75), (1, 16), (1, 6), (1, 3), (2, 3)]
  | 15 => [(1, 1967), (1, 110), (1, 23), (1, 8), (1, 3), (1, 2), (16, 17)]
  | 16 => [(1, 3325), (1, 159), (1, 31), (1, 10), (1, 4), (1, 2), (2, 3)]
  | 17 => [(1, 5605), (1, 230), (1, 42), (1, 13), (1, 6), (1, 3), (1, 2), (16, 17)]
  | 18 => [(1, 9425), (1, 332), (1, 56), (1, 18), (1, 7), (1, 4), (1, 2), (3, 4)]
  | 19 => [(1, 15816), (1, 476), (1, 75), (1, 23), (1, 9), (1, 4), (1, 3), (1, 2), (16, 17)]
  | 20 => [(1, 26497), (1, 681), (1, 100), (1, 29), (1, 12), (1, 6), (1, 3), (1, 2), (3, 4)]
  | 21 => [(1, 44324), (1, 971), (1, 132), (1, 37), (1, 15), (1, 7), (1, 4), (1, 3), (2, 3), (16, 17)]
  | 22 => [(1, 74049), (1, 1383), (1, 175), (1, 47), (1, 18), (1, 9), (1, 5), (1, 3), (1, 2), (3, 4)]
  | 23 => [(1, 123572), (1, 1967), (1, 230), (1, 59), (1, 23), (1, 11), (1, 6), (1, 4), (1, 2), (2, 3), (16, 17)]
  | 24 => [(1, 206013), (1, 2792), (1, 303), (1, 75), (1, 28), (1, 13), (1, 7), (1, 4), (1, 3), (1, 2), (3, 4)]
  | 25 => [(1, 343156), (1, 3958), (1, 397), (1, 94), (1, 34), (1, 16), (1, 8), (1, 5), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 26 => [(1, 571158), (1, 5605), (1, 520), (1, 118), (1, 42), (1, 19), (1, 10), (1, 6), (1, 4), (1, 3), (1, 2), (4, 5)]
  | 27 => [(1, 949999), (1, 7927), (1, 681), (1, 148), (1, 51), (1, 23), (1, 12), (1, 7), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 28 => [(1, 1579153), (1, 11202), (1, 889), (1, 185), (1, 62), (1, 27), (1, 14), (1, 8), (1, 5), (1, 3), (2, 5), (2, 3), (4, 5)]
  | 29 => [(1, 2623530), (1, 15816), (1, 1159), (1, 230), (1, 75), (1, 32), (1, 16), (1, 9), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 30 => [(1, 4356444), (1, 22314), (1, 1511), (1, 287), (1, 91), (1, 38), (1, 19), (1, 11), (1, 7), (1, 4), (1, 3), (1, 2), (2, 3), (4, 5)]
  | 31 => [(1, 7230746), (1, 31459), (1, 1967), (1, 356), (1, 110), (1, 45), (1, 23), (1, 13), (1, 8), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 32 => [(1, 11996560), (1, 44324), (1, 2558), (1, 443), (1, 132), (1, 54), (1, 26), (1, 15), (1, 9), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 33 => [(1, 19896140), (1, 62414), (1, 3325), (1, 549), (1, 159), (1, 64), (1, 31), (1, 17), (1, 10), (1, 6), (1, 5), (1, 3), (2, 5), (1, 2), (2, 3), (16, 17)]
  | 34 => [(1, 32986283), (1, 87842), (1, 4318), (1, 681), (1, 192), (1, 75), (1, 36), (1, 20), (1, 12), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 35 => [(1, 54671729), (1, 123572), (1, 5605), (1, 843), (1, 230), (1, 88), (1, 42), (1, 23), (1, 13), (1, 9), (1, 6), (1, 4), (1, 3), (2, 5), (3, 5), (3, 4), (16, 17)]
  | 36 => [(1, 90587470), (1, 173759), (1, 7270), (1, 1043), (1, 276), (1, 104), (1, 48), (1, 26), (1, 15), (1, 10), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 37 => [(1, 150058027), (1, 244230), (1, 9425), (1, 1289), (1, 332), (1, 122), (1, 56), (1, 30), (1, 18), (1, 11), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (3, 5), (3, 4), (16, 17)]
  | 38 => [(1, 248510624), (1, 343156), (1, 12212), (1, 1593), (1, 397), (1, 143), (1, 65), (1, 34), (1, 20), (1, 13), (1, 8), (1, 6), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 39 => [(1, 411465351), (1, 481988), (1, 15816), (1, 1967), (1, 476), (1, 168), (1, 75), (1, 39), (1, 23), (1, 14), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 40 => [(1, 681132085), (1, 676773), (1, 20476), (1, 2427), (1, 569), (1, 197), (1, 87), (1, 45), (1, 26), (1, 16), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 41 => [(1, 1127315946), (1, 949999), (1, 26497), (1, 2994), (1, 681), (1, 230), (1, 100), (1, 51), (1, 29), (1, 18), (1, 12), (1, 8), (1, 6), (1, 5), (2, 7), (2, 5), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 42 => [(1, 1865443431), (1, 1333168), (1, 34276), (1, 3692), (1, 813), (1, 269), (1, 115), (1, 58), (1, 33), (1, 20), (1, 13), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 43 => [(1, 3086355717), (1, 1870410), (1, 44324), (1, 4550), (1, 971), (1, 315), (1, 132), (1, 66), (1, 37), (1, 23), (1, 15), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 44 => [(1, 5105546054), (1, 2623530), (1, 57298), (1, 5605), (1, 1159), (1, 368), (1, 152), (1, 75), (1, 42), (1, 25), (1, 16), (1, 11), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (3, 5), (2, 3), (7, 8)]
  | _ => []

lemma good_small (n : ℕ) (h6 : 6 ≤ n) (h : n < 45) : Good n := by
  interval_cases n
  · exact good_of_check 5 (table 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 6 (table 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 7 (table 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 8 (table 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 9 (table 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 10 (table 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 11 (table 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 12 (table 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 13 (table 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 14 (table 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 15 (table 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 16 (table 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 17 (table 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 18 (table 19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 19 (table 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 20 (table 21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 21 (table 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 22 (table 23) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 23 (table 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 24 (table 25) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 25 (table 26) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 26 (table 27) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 27 (table 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 28 (table 29) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 29 (table 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 30 (table 31) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 31 (table 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 32 (table 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 33 (table 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 34 (table 35) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 35 (table 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 36 (table 37) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 37 (table 38) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 38 (table 39) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 39 (table 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 40 (table 41) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 41 (table 42) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 42 (table 43) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 43 (table 44) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The statement -/

/-- **Conjecture 21** of U. Shankar, "Synchronicity of descent and excedance enumerators in the
alternating subgroup" (arXiv:2404.01783), in the corrected range `n ≥ 6`: the polynomials
`∑ₖ P_{n,k} tᵏ` and `∑ₖ Q_{n,k} tᵏ`, where `P_{n,k}` and `Q_{n,k}` are the numbers of even and odd
permutations of `[n]` with `k` excedances, are real-rooted. The paper prints the range `n ≥ 5`; for
`n = 5` the even polynomial is `1 + 11t + 36t² + 11t³ + t⁴`, which is not real-rooted, see
`not_realRooted_five` and `printed_range_false` below. -/
def Statement : Prop := ∀ n : ℕ, 6 ≤ n → RealRooted (evenPoly n) ∧ RealRooted (oddPoly n)

theorem solution : Statement := by
  intro n hn
  refine main_of_good n hn ?_
  rcases Nat.lt_or_ge n 45 with h | h
  · exact good_small n hn h
  · exact good_large n h

/-- At `n = 5` the even polynomial is not real-rooted. -/
theorem not_realRooted_five : ¬ RealRooted (evenPoly 5) := by
  intro h
  have e : (2 * evenPoly 5 : ℝ[X]) = 2 * (1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4) := by
    have hA : A 5 = 1 + 26 * X + 66 * X ^ 2 + 26 * X ^ 3 + X ^ 4 := by
      ext k
      rw [show (5 : ℕ) = 4 + 1 from rfl, A_coeff]
      rcases Nat.lt_or_ge k 5 with hk | hk
      · interval_cases k <;> norm_num [E, coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
      · rw [E_gt 4 k (by omega)]
        have h0 : k ≠ 0 := by omega
        have h1 : 1 ≠ k := by omega
        have h2 : k ≠ 2 := by omega
        have h3 : k ≠ 3 := by omega
        have h4 : k ≠ 4 := by omega
        simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul, h0, h1, h2, h3, h4]
    rw [two_even, show (5 : ℕ) = 4 + 1 from rfl, D_eq, ← show (5 : ℕ) = 4 + 1 from rfl, hA]
    ring
  have e' : evenPoly 5 = 1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4 :=
    mul_left_cancel₀ (two_ne_zero) e
  -- all four complex zeros would be real, but the polynomial is positive on the real line
  have hpos : ∀ x : ℝ, 0 < 1 + 11 * x + 36 * x ^ 2 + 11 * x ^ 3 + x ^ 4 := by
    intro x
    nlinarith [sq_nonneg (x ^ 2 + 11 / 2 * x + 1), sq_nonneg x, sq_nonneg (x + 1),
      sq_nonneg (11 / 2 * x + 1)]
  obtain ⟨z, hz⟩ := Complex.exists_root (f := (evenPoly 5).map (algebraMap ℝ ℂ)) (by
    rw [degree_map, e']
    have : (1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4 : ℝ[X]).degree = 4 := by compute_degree!
    rw [this]; norm_num)
  have hz' : aeval z (evenPoly 5) = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
  have hr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h z hz')
  rw [hr, e'] at hz'
  have := hpos z.re
  simp only [map_add, map_mul, map_one, map_pow, aeval_X, map_ofNat] at hz'
  have h0 : 1 + 11 * z.re + 36 * z.re ^ 2 + 11 * z.re ^ 3 + z.re ^ 4 = 0 := by exact_mod_cast hz'
  linarith

/-- The conjecture with the range `n ≥ 5` printed in the paper fails (only) at `n = 5`. -/
theorem printed_range_false :
    ¬ ∀ n : ℕ, 5 ≤ n → RealRooted (evenPoly n) ∧ RealRooted (oddPoly n) :=
  fun h => not_realRooted_five (h 5 le_rfl).1

end Swarm
