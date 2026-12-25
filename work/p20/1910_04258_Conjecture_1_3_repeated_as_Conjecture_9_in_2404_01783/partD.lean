/-! ### Part D: signs for small `n`, by integer arithmetic -/

/-- Coefficients of `(1 - X) * f`. -/
def dif : ℤ → List ℤ → List ℤ
  | _, [] => []
  | p, x :: l => (x - p) :: dif x l

/-- Iterated `dif`. -/
def difs : ℕ → List ℤ → List ℤ
  | 0, l => l
  | m + 1, l => dif 0 (difs m l)

/-- Homogeneous evaluation `∑ c_k (-a)^k b^(len-1-k)`; returns the value and `b ^ len`. -/
def ev (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: l => let r := ev a b l; (c * r.2 - a * r.1, b * r.2)

/-- List of the coefficients of `2 A_n^e`. -/
def cf (n : ℕ) (e : ℤˣ) : List ℤ := difs (n + 1) ((List.range (n + 1)).map (val n e))

lemma dif_length (p : ℤ) (l : List ℤ) : (dif p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [dif, ih]

lemma difs_length (m : ℕ) (l : List ℤ) : (difs m l).length = l.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [difs, dif_length, ih]

lemma dif_get (p : ℤ) (l : List ℤ) (k : ℕ) (hk : k < l.length) :
    (dif p l).getD k 0 = l.getD k 0 - (if k = 0 then p else l.getD (k - 1) 0) := by
  induction l generalizing p k with
  | nil => simp at hk
  | cons x l ih =>
    rcases k with _ | k
    · simp [dif]
    · have hk' : k < l.length := by simpa using hk
      simp only [dif, List.getD_cons_succ]
      rw [ih x k hk']
      rcases k with _ | k <;> simp

lemma difs_get (m : ℕ) (l : List ℤ) (φ : PowerSeries ℝ)
    (h : ∀ k < l.length, ((l.getD k 0 : ℤ) : ℝ) = PowerSeries.coeff k φ) :
    ∀ k < l.length, (((difs m l).getD k 0 : ℤ) : ℝ) =
      PowerSeries.coeff k ((1 - PowerSeries.X) ^ m * φ) := by
  induction m with
  | zero => simpa [difs] using h
  | succ m ih =>
    intro k hk
    rw [difs, dif_get _ _ _ (by rwa [difs_length]), pow_succ', mul_assoc, sub_mul, one_mul, map_sub]
    push_cast
    rw [ih k hk]
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
        ih k (by omega)]

lemma cf_coeff {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {k : ℕ} (hk : k < n + 1) :
    (((cf n e).getD k 0 : ℤ) : ℝ) = (2 * A n e).coeff k := by
  have := difs_get (n + 1) ((List.range (n + 1)).map (val n e))
    (PowerSeries.mk (fun k => (val n e k : ℝ))) (by
      intro k hk
      have hk' : k < n + 1 := by simpa using hk
      rw [PowerSeries.coeff_mk, List.getD_eq_getElem _ _ hk]
      simp) k (by simpa using hk)
  rw [gf n hn e, Polynomial.coeff_coe] at this
  exact this

lemma ev_spec (a b : ℤ) (hb : 0 < b) (l : List ℤ) :
    (ev a b l).2 = b ^ l.length ∧
    ((ev a b l).1 : ℝ) * b = (b : ℝ) ^ l.length *
      ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ k := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  induction l with
  | nil => simp [ev]
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp only [ev, h1, List.length_cons, pow_succ']; , ?_⟩
    simp only [ev, h1, List.length_cons]
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    have : ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ (k + 1) =
        -((a : ℝ) / b) * ∑ k ∈ range l.length, ((l.getD k 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    rw [this]
    push_cast
    rw [sub_mul, mul_assoc (a : ℝ), h2, pow_succ]
    field_simp
    ring

lemma ev_sign {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) (a b : ℤ) (hb : 0 < b) (j : ℕ)
    (h : 0 < (-1) ^ j * (ev a b (cf n e)).1) :
    0 < (-1 : ℝ) ^ j * (A n e).eval (-((a : ℝ) / b)) := by
  have hl : (cf n e).length = n + 1 := by unfold cf; rw [difs_length]; simp
  have hd : (2 * A n e).natDegree < n + 1 := by
    have h1 := natDegree_A hn e
    have h2 : (2 * A n e).natDegree ≤ (A n e).natDegree := by
      rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
      exact Polynomial.natDegree_C_mul_le _ _
    rcases st_cases (e * rs n) with h | h <;> omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := (ev_spec a b hb (cf n e)).2
  rw [hl, sum_congr rfl (fun k hk => by rw [cf_coeff hn e (mem_range.1 hk)]),
    ← Polynomial.eval_eq_sum_range' hd] at h1
  have h2 : (0 : ℝ) < (-1) ^ j * (ev a b (cf n e)).1 := by exact_mod_cast h
  have h3 : 0 < ((-1 : ℝ) ^ j * (ev a b (cf n e)).1) * b := mul_pos h2 hb'
  rw [mul_assoc, h1, Polynomial.eval_mul] at h3
  have h4 : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  have h5 : 0 < (b : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ j * (A n e).eval (-((a : ℝ) / b))) := by
    have e2 : Polynomial.eval (-((a : ℝ) / b)) (2 : Polynomial ℝ) = 2 := by simp
    rw [e2] at h3
    nlinarith [h3]
  exact (mul_pos_iff_of_pos_left h4).1 h5

/-- The finite check for one `n` and a list of points `a / b`. -/
def chk (n : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.length = (n + 1) / 2 &&
  (l.all fun p => decide (0 < p.1 ∧ p.1 < p.2)) &&
  ((List.range ((n + 1) / 2 - 1)).all fun i =>
    decide ((l.getD i (0, 1)).1 * (l.getD (i + 1) (0, 1)).2 < (l.getD (i + 1) (0, 1)).1 * (l.getD i (0, 1)).2)) &&
  (let c := cf n 1
   (List.range ((n + 1) / 2)).all fun i =>
    decide (0 < (-1 : ℤ) ^ (i + 1) * (ev (l.getD i (0, 1)).1 (l.getD i (0, 1)).2 c).1)) &&
  (let c := cf n (-1)
   (List.range ((n + 1) / 2)).all fun i =>
    decide (i = 0 ∨ 0 < (-1 : ℤ) ^ (i + 1) * (ev (l.getD i (0, 1)).1 (l.getD i (0, 1)).2 c).1))

lemma real_of_chk {n : ℕ} (hn : 3 ≤ n) (l : List (ℕ × ℕ)) (h : chk n l = true)
    (e : ℤˣ) {z : ℂ} (hz : Polynomial.aeval z (A n e) = 0) : z.im = 0 := by
  unfold chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp : ∀ i, i < (n + 1) / 2 → 0 < (l.getD i (0, 1)).1 ∧ (l.getD i (0, 1)).1 < (l.getD i (0, 1)).2 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h2 _ (List.getElem_mem _)
  refine real_of_signs hn (fun j => ((l.getD (j - 1) (0, 1)).1 : ℝ) / ((l.getD (j - 1) (0, 1)).2 : ℝ))
    ?_ ?_ ?_ e hz
  · intro j h1 h2
    obtain ⟨a, b⟩ := hp (j - 1) (by omega)
    have a' : (0 : ℝ) < (l.getD (j - 1) (0, 1)).1 := by exact_mod_cast a
    have b' : ((l.getD (j - 1) (0, 1)).1 : ℝ) < (l.getD (j - 1) (0, 1)).2 := by exact_mod_cast b
    exact ⟨div_pos a' (a'.trans b'), (div_lt_one (a'.trans b')).2 b'⟩
  · intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have a := hp i (by omega)
    have b := hp (i + 1) (by omega)
    have c := h3 i (by omega)
    simp only [Nat.add_sub_cancel]
    rw [div_lt_div_iff₀ (by exact_mod_cast a.1.trans a.2) (by exact_mod_cast b.1.trans b.2)]
    exact_mod_cast c
  · intro e j hj1 hj2
    have hs : 1 ≤ st e := by rcases st_cases e with h | h <;> omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have a := hp i (by omega)
    simp only [Nat.add_sub_cancel]
    have := ev_sign (n := n) (by omega) e ((l.getD i (0, 1)).1 : ℤ) ((l.getD i (0, 1)).2 : ℤ)
      (by exact_mod_cast a.1.trans a.2) (i + 1) (by
        rcases st_cases e with ⟨he, hs⟩ | ⟨he, hs⟩
        · rw [he]; exact h4 i (by omega)
        · rw [he]
          rcases h5 i (by omega) with h | h
          · omega
          · exact h)
    exact_mod_cast this

