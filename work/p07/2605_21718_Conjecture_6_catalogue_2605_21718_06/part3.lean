
/-! ### The finite base -/

/-- multiply by `expand (X ↦ X^k)` of `J (L l)`; `f` is fuel -/
def mulA : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, p => p
  | f+1, k, l, p => if l % 2 = 1 then pwL k 1 p else pwL k 1 (mulA f (2*k) (l/2) p)

lemma toP_mulA (f k l : ℕ) (p : List ℕ) (h : l ≤ f) (hl : 0 < l) (hk : 0 < k) :
    toP (mulA f k l p) = expand ℤ k (J (L l)) * toP p := by
  induction f generalizing k l with
  | zero => omega
  | succ f ih =>
    rw [mulA]
    split_ifs with h1
    · obtain ⟨r, rfl⟩ : ∃ r, l = 2*r+1 := ⟨l/2, by omega⟩
      rw [toP_pwL, L_odd, J_two]; simp
    · obtain ⟨r, rfl⟩ : ∃ r, l = 2*r := ⟨l/2, by omega⟩
      rw [toP_pwL, show 2*r/2 = r by omega, ih (2*k) r (by omega) (by omega) (by omega),
        L_even r (by omega), ← J_double, map_mul, expand_expand, mul_comm k 2]
      simp; ring

/-- `[N m, N (m-1), ..., N 0]` as coefficient lists -/
def tab : ℕ → List (List ℕ)
  | 0 => [[1]]
  | m+1 => let t := tab m
    addL (mulA (m+1) 2 (m+1) (t.headD [])) (pwL 1 (2*(m+1)) (exL (t.getD (m - (m+1)/2) []))) :: t

lemma tab_ok (m : ℕ) : ∀ i ≤ m, toP ((tab m).getD i []) = N (m-i) := by
  induction m with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            simp [tab, toP, N_zero]
  | succ m ih =>
    intro i hi
    rcases i with _ | i
    · have h0 := ih 0 (by omega)
      have h1 := ih (m - (m+1)/2) (by omega)
      rw [show m - (m - (m+1)/2) = (m+1)/2 by omega] at h1
      have h2 : (tab m).headD [] = (tab m).getD 0 [] := by cases tab m <;> simp
      simp only [tab, List.getD_cons_zero, Nat.sub_zero]
      rw [toP_addL, toP_mulA _ _ _ _ le_rfl (by omega) (by norm_num), toP_pwL, toP_exL, h1, h2, h0,
        N_succ, pow_one, Nat.sub_zero]
    · have := ih i (by omega)
      simp only [tab, List.getD_cons_succ]
      rw [this]; congr 1; omega

/-- the first `n` steps satisfy `a (R+e) ≤ R b`: slope `1/R` for `e = 1`, monotone for `e = 0` -/
def incr (e R : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, a :: b :: l => decide (a * (R+e) ≤ R * b) && incr e R n (b :: l)
  | _+1, _ => false

lemma incr_ok (e R n : ℕ) (l : List ℕ) (h : incr e R n l = true) :
    ∀ k < n, l.getD k 0 * (R+e) ≤ R * l.getD (k+1) 0 := by
  induction n generalizing l with
  | zero => intro k hk; omega
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [incr] at h
    · simp [incr] at h
    · simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk
      rcases k with _ | k
      · simpa using h.1
      · have := ih _ h.2 k (by omega); simpa using this

/-- `cc` with fuel, for evaluation -/
def ccF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m = 0 then 0 else m + 2 * ccF f (m/2)

lemma ccF_eq (f m : ℕ) (h : m < f) : ccF f m = cc m := by
  induction f generalizing m with
  | zero => omega
  | succ f ih =>
    rw [ccF]; split_ifs with h0
    · subst h0; simp [cc]
    · rw [ih _ (by omega), cc_eq m]

/-- all checks: entry `i` of the table is `N (m-i)` -/
def chkAll (m : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, l :: t => (if 22 ≤ m - i then incr 1 (2^((m-i)/2)) (ccF (m-i+1) (m-i)) l else incr 0 1 (ccF (m-i+1) (m-i)) l) && chkAll m (i+1) t

lemma chkAll_ok (m i : ℕ) (t : List (List ℕ)) (h : chkAll m i t = true) :
    ∀ j < t.length, (if 22 ≤ m - (i+j) then
      incr 1 (2^((m-(i+j))/2)) (ccF (m-(i+j)+1) (m-(i+j))) (t.getD j [])
      else incr 0 1 (ccF (m-(i+j)+1) (m-(i+j))) (t.getD j [])) = true := by
  induction t generalizing i with
  | nil => intro j hj; simp at hj
  | cons l t ih =>
    simp only [chkAll, Bool.and_eq_true] at h
    intro j hj
    rcases j with _ | j
    · simpa using h.1
    · have := ih (i+1) h.2 j (by simpa using hj)
      rw [show i+1+j = i+(j+1) by ring] at this; simpa using this

lemma tab_len (m : ℕ) : (tab m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [tab, ih]

lemma base_chk : chkAll 51 0 (tab 51) = true := by decide +kernel

lemma slope_mono {m : ℕ} {R : ℤ} (hR : 0 < R)
    (h : ∀ k < cc m, (N m).coeff k ≤ R * ((N m).coeff (k+1) - (N m).coeff k)) :
    Mono (cc m) (N m) := by
  intro k hk
  have h1 := h k hk
  have h2 := N_nn m k
  by_contra h3
  have : R * ((N m).coeff (k+1) - (N m).coeff k) < 0 := mul_neg_of_pos_of_neg hR (by omega)
  omega

lemma base (m : ℕ) (hm : m ≤ 51) : Mono (cc m) (N m) ∧
    (22 ≤ m → ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k)) := by
  have h1 := chkAll_ok 51 0 _ base_chk (51-m) (by rw [tab_len]; omega)
  rw [show 51 - (0 + (51-m)) = m by omega, ccF_eq _ _ (by omega)] at h1
  have h3 := tab_ok 51 (51-m) (by omega)
  rw [show 51-(51-m) = m by omega] at h3
  by_cases h : 22 ≤ m
  · rw [ite_eq_left h] at h1
    have key : ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k) := by
      intro k hk
      have h2 := incr_ok _ _ _ _ h1 k hk
      rw [← h3, toP_coeff, toP_coeff]
      zify at h2; push_cast at h2; linarith
    exact ⟨slope_mono (by positivity) key, fun _ => key⟩
  · rw [ite_eq_right h] at h1
    refine ⟨fun k hk => ?_, fun h' => absurd h' h⟩
    have h2 := incr_ok _ _ _ _ h1 k hk
    rw [← h3, toP_coeff, toP_coeff]
    zify at h2; push_cast at h2; linarith

lemma N_main (m : ℕ) : Mono (cc m) (N m) ∧
    (22 ≤ m → ∀ k < cc m, (N m).coeff k ≤ 2^(m/2) * ((N m).coeff (k+1) - (N m).coeff k)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases le_or_gt m 51 with h | h
    · exact base m h
    · have := main_step m (by omega) (fun a ha => (ih a ha).1) ((ih (m/2) (by omega)).2 (by omega))
      exact ⟨slope_mono (by positivity) this, fun _ => this⟩

end Swarm
