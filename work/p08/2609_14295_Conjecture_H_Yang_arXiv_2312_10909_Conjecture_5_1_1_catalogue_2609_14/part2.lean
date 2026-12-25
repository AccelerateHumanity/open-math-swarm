
/-! ### Kernel computation of the coefficients -/

/-- positive part of the pentagonal sum at `x` -/
def posN (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posN x j + x ^ (j * (6 * j + 1)) + x ^ ((j + 1) * (6 * j + 5))
/-- negative part of the pentagonal sum at `x` -/
def negN (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => negN x j + x ^ ((2 * j + 1) * (3 * j + 1)) + x ^ ((2 * j + 1) * (3 * j + 2))

lemma Q_eval (x J : ℕ) : (Q (2 * J)).eval (x : ℤ) = posN x J - negN x J := by
  induction J with
  | zero => simp [Q, posN, negN]
  | succ j ih =>
    have e1 : 2 * j * (3 * (2 * j) + 1) / 2 = j * (6 * j + 1) := by
      rw [show 2 * j * (3 * (2 * j) + 1) = 2 * (j * (6 * j + 1)) by ring]; simp
    have e2 : (2 * j + 1) * (3 * (2 * j) + 2) / 2 = (2 * j + 1) * (3 * j + 1) := by
      rw [show (2 * j + 1) * (3 * (2 * j) + 2) = 2 * ((2 * j + 1) * (3 * j + 1)) by ring]; simp
    have e3 : (2 * j + 1) * (3 * (2 * j + 1) + 1) / 2 = (2 * j + 1) * (3 * j + 2) := by
      rw [show (2 * j + 1) * (3 * (2 * j + 1) + 1) = 2 * ((2 * j + 1) * (3 * j + 2)) by ring]; simp
    have e4 : (2 * j + 1 + 1) * (3 * (2 * j + 1) + 2) / 2 = (j + 1) * (6 * j + 5) := by
      rw [show (2 * j + 1 + 1) * (3 * (2 * j + 1) + 2) = 2 * ((j + 1) * (6 * j + 5)) by ring]; simp
    have hQ : Q (2 * (j + 1)) = Q (2 * j)
        + (Polynomial.X ^ (j * (6 * j + 1)) - Polynomial.X ^ ((2 * j + 1) * (3 * j + 1)))
        - (Polynomial.X ^ ((2 * j + 1) * (3 * j + 2)) - Polynomial.X ^ ((j + 1) * (6 * j + 5))) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Q, Finset.sum_range_succ, Finset.sum_range_succ,
        ← Q, e1, e2, e3, e4]
      simp [pow_succ, pow_mul]; ring
    rw [hQ]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ih,
      posN, negN]
    push_cast; ring

lemma T_lt (a : ℕ → ℕ) (N x : ℕ) (h : ∀ i < N, a i < x) : T a N x < x ^ N := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h N (by omega)
    rw [T, Finset.sum_range_succ, ← T, pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ N) (Nat.succ_le_of_lt h2)]

lemma T_digit (a : ℕ → ℕ) (N x n : ℕ) (h : ∀ i < N, a i < x) (hn : n < N) :
    T a N x / x ^ n % x = a n := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    have h0 : ∀ i < N, a i < x := fun i hi => h i (by omega)
    rw [T, Finset.sum_range_succ, ← T]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h1
      rw [show a (n + c + 1) * x ^ (n + c + 1) = x ^ n * (x * (a (n + c + 1) * x ^ c)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h0 h1
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (T_lt a n x h0), zero_add,
        Nat.mod_eq_of_lt (h n (by omega))]

lemma digit_congr (A D N x n : ℕ) (hx : 0 < x) (hn : n < N) (h : A ≡ D [MOD x ^ N]) :
    A / x ^ n % x = D / x ^ n % x := by
  have h1 : A ≡ D [MOD x ^ n * x] := h.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ hn)
  rw [Nat.div_mod_eq_mod_mul_div, Nat.div_mod_eq_mod_mul_div, h1]

lemma cancel (A D B N : ℕ) (q r : ℤ) (hq : q % 2 = 1)
    (h1 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (A : ℤ) * q - r) (h2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * q - r) :
    A ≡ D [MOD (2 ^ B) ^ N] := by
  have h3 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ ((D : ℤ) - A) * q := by
    have := dvd_sub h2 h1
    convert this using 1; ring
  have hc : IsCoprime ((((2 ^ B : ℕ) : ℤ)) ^ N) q := by
    refine IsCoprime.pow_left ?_
    push_cast
    refine IsCoprime.pow_left ?_
    exact ⟨-(q / 2), 1, by have := Int.emod_add_mul_ediv q 2; linarith⟩
  have h4 := hc.dvd_of_dvd_mul_right h3
  refine (Nat.modEq_iff_dvd).2 ?_
  exact_mod_cast h4

/-- apply a function to an evaluated numeral -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- Newton iteration for the inverse of `f` modulo `M` -/
def inv (M f : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => force (inv M f s) fun d => d * (M + 2 - d * f % M) % M

/-- compare consecutive base-`x` digits of `D`, from position `n`, with a list -/
def digits (D x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: vs => (D / x ^ n % x == v) && digits D x (n + 1) vs

lemma digits_spec (D x : ℕ) (vs : List ℕ) (n : ℕ) (h : digits D x n vs = true) (i : ℕ)
    (hi : i < vs.length) : D / x ^ (n + i) % x = vs.getD i 0 := by
  induction vs generalizing n i with
  | nil => simp at hi
  | cons v vs ih =>
    simp only [digits, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (n + 1) h.2 i (by simpa using hi)
      rw [show n + (i + 1) = n + 1 + i by ring, this]; simp

/-- certificate for values of `p` -/
def certP (B N J s n : ℕ) (vs : List ℕ) : Bool :=
  force (2 ^ B) fun x => force (x ^ N) fun M => force (posN x J) fun a => force (negN x J) fun b =>
  force ((a + (M - b % M)) % M) fun f => force (inv M f s) fun D =>
    (D * a % M == (D * b + 1) % M) && ((a + b) % 2 == 1) && digits D x n vs

/-- certificate for values of `p̄` -/
def certO (B N J s n : ℕ) (vs : List ℕ) : Bool :=
  force (2 ^ B) fun x => force (x ^ N) fun M => force (posN x J) fun a => force (negN x J) fun b =>
  force ((a + (M - b % M)) % M) fun f => force (inv M f s) fun g =>
  force (posN (x ^ 2) J) fun a2 => force (negN (x ^ 2) J) fun b2 =>
  force ((a2 + (M - b2 % M)) % M) fun h => force (h * (g * g % M) % M) fun D =>
    ((D * (a * a + b * b) + b2) % M == (D * (2 * (a * b)) + a2) % M) && ((a + b) % 2 == 1)
      && digits D x n vs

lemma certP_spec (B N J s n : ℕ) (vs : List ℕ) (h : certP B N J s n vs = true)
    (hB : N ≤ B) (hJ : N ≤ J * (6 * J + 1)) (hn : n + vs.length ≤ N) (i : ℕ) (hi : i < vs.length) :
    p (n + i) = ((vs.getD i 0 : ℕ) : ℚ) := by
  simp only [certP, force_eq, Bool.and_eq_true, beq_iff_eq] at h
  generalize inv _ _ s = D at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hJ' : N ≤ 2 * J * (3 * (2 * J) + 1) / 2 := by
    rw [show 2 * J * (3 * (2 * J) + 1) = 2 * (J * (6 * J + 1)) by ring]; simpa using hJ
  have hd := P_dvd N (2 * J) (2 ^ B) hJ'
  rw [Q_eval] at hd
  have hd2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J) - 1 := by
    have := (Nat.modEq_iff_dvd).1 (Nat.ModEq.symm h1)
    push_cast at this ⊢
    convert this using 1; ring
  have hc := cancel _ D B N _ _ (by omega) hd hd2
  have hlt : ∀ i < N, Fintype.card (Nat.Partition i) < 2 ^ B := fun i hi =>
    (card_partition_le i).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := digit_congr _ D N (2 ^ B) (n + i) (by positivity) (by omega) hc
  rw [T_digit _ N _ _ hlt (by omega), digits_spec D _ vs n h3 i hi] at this
  rw [p, Nat.card_eq_fintype_card, this]

lemma certO_spec (B N J s n : ℕ) (vs : List ℕ) (h : certO B N J s n vs = true)
    (hB : 2 * N ≤ B) (hJ : N ≤ J * (6 * J + 1)) (hn : n + vs.length ≤ N) (i : ℕ)
    (hi : i < vs.length) : pbar (n + i) = ((vs.getD i 0 : ℕ) : ℚ) := by
  simp only [certO, force_eq, Bool.and_eq_true, beq_iff_eq] at h
  generalize _ * (inv _ _ s * inv _ _ s % _) % _ = D at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hJ' : N ≤ 2 * J * (3 * (2 * J) + 1) / 2 := by
    rw [show 2 * J * (3 * (2 * J) + 1) = 2 * (J * (6 * J + 1)) by ring]; simpa using hJ
  have hd := O_dvd N (2 * J) (2 ^ B) hJ'
  have hsq := Q_eval ((2 ^ B) ^ 2) J
  rw [Nat.cast_pow (2 ^ B) 2] at hsq
  rw [hsq, Q_eval] at hd
  have hd2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * (((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J)
      * ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J))
      - ((posN ((2 ^ B) ^ 2) J : ℤ) - negN ((2 ^ B) ^ 2) J) := by
    have := (Nat.modEq_iff_dvd).1 (Nat.ModEq.symm h1)
    push_cast at this ⊢
    convert this using 1; ring
  have hodd : ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J) % 2 = 1 := by omega
  have hc := cancel _ D B N _ _ (by rw [Int.mul_emod, hodd]; rfl) hd hd2
  have hlt : ∀ i < N, opart i < 2 ^ B := fun i hi =>
    (opart_le i).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := digit_congr _ D N (2 ^ B) (n + i) (by positivity) (by omega) hc
  rw [T_digit _ N _ _ hlt (by omega), digits_spec D _ vs n h3 i hi] at this
  rw [pbar, card_overpartition, this]

