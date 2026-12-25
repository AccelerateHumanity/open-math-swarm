
/-! ### The Hecke algebra -/

open Equiv

lemma swap_lt_iff {n : ℕ} {a b : Fin n} (hab : (b : ℕ) = a + 1) (x y : Fin n) :
    swap a b x < swap a b y ↔ (x < y ∧ ¬ (x = a ∧ y = b)) ∨ (x = b ∧ y = a) := by
  simp only [swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

lemma inversions_mul_swap {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w a < w b) : inversions (w * swap a b) = inversions w + 1 := by
  classical
  unfold inversions
  have hne : ((b, a) : Fin n × Fin n) ∉
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) := by
    simp only [Finset.mem_filter, Fin.lt_def]; omega
  have ss : ∀ z, swap a b (swap a b z) = z := fun z => by simp
  rw [← Finset.card_insert_of_notMem hne]
  refine Finset.card_bij' (fun p _ => (swap a b p.1, swap a b p.2))
    (fun p _ => (swap a b p.1, swap a b p.2)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Perm.mul_apply, Prod.mk.injEq] at hp ⊢
    obtain ⟨h1, h2⟩ := hp
    by_cases h : x = a ∧ y = b
    · left; obtain ⟨rfl, rfl⟩ := h; simp
    · right; exact ⟨(swap_lt_iff hab x y).2 (Or.inl ⟨h1, h⟩), h2⟩
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_insert, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Perm.mul_apply, Prod.mk.injEq, ss] at hp ⊢
    rcases hp with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · simp only [swap_apply_left, swap_apply_right]
      exact ⟨by rw [Fin.lt_def]; omega, hw⟩
    · refine ⟨(swap_lt_iff hab x y).2 (Or.inl ⟨h1, ?_⟩), h2⟩
      rintro ⟨rfl, rfl⟩; exact absurd h2 (not_lt.2 hw.le)

lemma inversions_inv {n : ℕ} (w : Perm (Fin n)) : inversions w⁻¹ = inversions w := by
  unfold inversions
  refine Finset.card_bij' (fun p _ => (w⁻¹ p.2, w⁻¹ p.1)) (fun p _ => (w p.2, w p.1))
    ?_ ?_ (by simp) (by simp)
  · rintro ⟨x, y⟩ hp; simpa [and_comm] using hp
  · rintro ⟨x, y⟩ hp; simpa [and_comm] using hp

lemma inversions_swap_mul {n : ℕ} (w : Perm (Fin n)) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    (hw : w⁻¹ a < w⁻¹ b) : inversions (swap a b * w) = inversions w + 1 := by
  rw [← inversions_inv, mul_inv_rev, swap_inv, inversions_mul_swap _ hab hw, inversions_inv]

lemma inversions_one {n : ℕ} : inversions (1 : Perm (Fin n)) = 0 := by
  unfold inversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ _ ⟨h1, h2⟩
  exact absurd h1 (not_lt.2 (le_of_lt h2))

lemma inversions_swap {n : ℕ} {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    inversions (swap a b) = 1 := by
  have := inversions_mul_swap (1 : Perm (Fin n)) hab (by rw [Perm.one_apply, Perm.one_apply, Fin.lt_def]; omega)
  rwa [one_mul, inversions_one] at this

lemma cycleIcc_succ {n : ℕ} {a b w : Fin n} (hab : (b : ℕ) = a + 1) (hw : a < w) :
    Fin.cycleIcc a w = swap a b * Fin.cycleIcc b w := by
  have hn : NeZero n := ⟨by have := a.2; omega⟩
  have hbw : b ≤ w := by rw [Fin.le_def]; rw [Fin.lt_def] at hw; omega
  have hv : ∀ (c x : Fin n), c ≤ x → x < w → ((Fin.cycleIcc c w x : Fin n) : ℕ) = x + 1 := by
    intro c x h1 h2
    rw [Fin.cycleIcc_of_ge_of_lt h1 h2, Fin.val_add_one_of_lt' (by rw [Fin.lt_def] at h2; omega)]
  ext x
  rw [Perm.mul_apply]
  rcases lt_trichotomy x w with hx | rfl | hx
  · rcases lt_trichotomy x a with hxa | rfl | hxa
    · rw [Fin.cycleIcc_of_lt hxa, Fin.cycleIcc_of_lt (by rw [Fin.lt_def] at *; omega),
        swap_apply_of_ne_of_ne hxa.ne (by rw [Fin.lt_def] at hxa; rw [Ne, Fin.ext_iff]; omega)]
    · rw [hv _ _ le_rfl hx, Fin.cycleIcc_of_lt (by rw [Fin.lt_def]; omega), swap_apply_left, hab]
    · have hbx : b ≤ x := by rw [Fin.lt_def] at hxa; rw [Fin.le_def]; omega
      have h1 := hv _ _ hbx hx
      rw [hv _ _ hxa.le hx, swap_apply_of_ne_of_ne, h1]
      · rw [Ne, Fin.ext_iff, h1]; rw [Fin.lt_def] at hxa; omega
      · rw [Ne, Fin.ext_iff, h1]; rw [Fin.lt_def] at hxa; omega
  · rw [Fin.cycleIcc_of_last hw.le, Fin.cycleIcc_of_last hbw, swap_apply_right]
  · rw [Fin.cycleIcc_of_gt hx, Fin.cycleIcc_of_gt hx,
      swap_apply_of_ne_of_ne (hw.trans hx).ne' (hbw.trans_lt hx).ne']

section assemble

variable {k : Type*} [CommRing k] {q : k} {n : ℕ} {H : Type*} [Ring H] [Algebra k H]
  {T : Module.Basis (Perm (Fin n)) k H}

lemma IsHeckeBasis.map_one (h : IsHeckeBasis q T) : T 1 = 1 := by
  have key : LinearMap.mulLeft k (T 1) = LinearMap.id := by
    refine T.ext fun w => ?_
    rw [LinearMap.mulLeft_apply, LinearMap.id_apply,
      h.mul_of_length 1 w (by rw [one_mul, inversions_one, zero_add]), one_mul]
  simpa using LinearMap.congr_fun key 1

lemma IsHeckeBasis.swap_mul (h : IsHeckeBasis q T) {a b : Fin n} (hab : (b : ℕ) = a + 1)
    {w : Perm (Fin n)} (hw : w⁻¹ a < w⁻¹ b) : T (swap a b) * T w = T (swap a b * w) :=
  h.mul_of_length _ _ (by rw [inversions_swap_mul w hab hw, inversions_swap hab, add_comm])

lemma shuffle_step (h : IsHeckeBasis q T) {a b : Fin n} (hab : (b : ℕ) = a + 1) :
    shuffle T a = 1 + T (swap a b) * shuffle T b := by
  have hn : NeZero n := ⟨by have := a.2; omega⟩
  have e : Finset.Ici a = insert a (Finset.Ici b) := by
    ext x; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega
  unfold shuffle
  rw [e, Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def]; omega), Fin.cycleIcc_eq,
    h.map_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.mem_Ici] at hw
  have ha : a < b := by rw [Fin.lt_def]; omega
  rw [h.swap_mul hab, ← cycleIcc_succ hab (ha.trans_le hw)]
  have e1 : (Fin.cycleIcc b w)⁻¹ a = a := by
    rw [Perm.inv_eq_iff_eq, Fin.cycleIcc_of_lt ha]
  have e2 : (Fin.cycleIcc b w)⁻¹ b = w := by
    rw [Perm.inv_eq_iff_eq, Fin.cycleIcc_of_last hw]
  rw [e1, e2]; exact ha.trans_le hw

lemma shuffle_last (h : IsHeckeBasis q T) {a : Fin n} (ha : (a : ℕ) + 1 = n) :
    shuffle T a = 1 := by
  have hn : NeZero n := ⟨by omega⟩
  have e : Finset.Ici a = {a} := by
    ext x; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [shuffle, e, Finset.sum_singleton, Fin.cycleIcc_eq, h.map_one]

/-- The generators indexed by natural numbers. -/
noncomputable def gen (T : Module.Basis (Perm (Fin n)) k H) (i : ℕ) : H :=
  if h : i + 1 < n then T (swap ⟨i, by omega⟩ ⟨i+1, h⟩) else 0

/-- The shuffles indexed by natural numbers. -/
noncomputable def shuf (T : Module.Basis (Perm (Fin n)) k H) (i : ℕ) : H :=
  if h : i < n then shuffle T ⟨i, h⟩ else 0

lemma swap_braid {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swap a b * swap b c * swap a b = swap b c * swap a b * swap b c := by
  ext x
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

lemma core (h : IsHeckeBasis q T) (hn : 0 < n) :
    Core (n-1) (algebraMap k H q) (gen T) (shuf T) where
  central a := Algebra.commutes q a
  quad i hi := by
    have := h.quadratic ⟨i, by omega⟩ ⟨i+1, by omega⟩ rfl
    simp only [gen, dite_eq_left (show i + 1 < n by omega)]
    set x := T (swap (⟨i, by omega⟩ : Fin n) ⟨i+1, by omega⟩)
    rw [← sub_eq_zero, ← this]; noncomm_ring
  braid i hi := by
    have h1 : i + 1 < n := by omega
    have h2 : i + 1 + 1 < n := by omega
    simp only [gen, h1, h2, dite_true]
    set a : Fin n := ⟨i, by omega⟩
    set b : Fin n := ⟨i+1, by omega⟩
    set c : Fin n := ⟨i+1+1, by omega⟩
    have hab : (b : ℕ) = a + 1 := rfl
    have hbc : (c : ℕ) = b + 1 := rfl
    have nab : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
    have nac : a ≠ c := by rw [Ne, Fin.ext_iff]; omega
    have nbc : b ≠ c := by rw [Ne, Fin.ext_iff]; omega
    have lab : a < b := by rw [Fin.lt_def]; omega
    have lbc : b < c := by rw [Fin.lt_def]; omega
    rw [mul_assoc, mul_assoc, h.swap_mul hbc (w := swap a b), h.swap_mul hab (w := swap b c),
      h.swap_mul hab, h.swap_mul hbc, ← mul_assoc, ← mul_assoc, swap_braid nab nac nbc]
    · simp [mul_inv_rev, swap_apply_of_ne_of_ne nab nac, swap_apply_of_ne_of_ne nac.symm nbc.symm, lab]
    · simp [mul_inv_rev, swap_apply_of_ne_of_ne nab nac, swap_apply_of_ne_of_ne nac.symm nbc.symm, lbc]
    · simp [swap_apply_of_ne_of_ne nab nac, lab.trans lbc]
    · simp [swap_apply_of_ne_of_ne nac.symm nbc.symm, lab.trans lbc]
  comm i j hij hj := by
    have h1 : i + 1 < n := by omega
    have h2 : j + 1 < n := by omega
    simp only [gen, h1, h2, dite_true]
    set a : Fin n := ⟨i, by omega⟩ with ha
    set b : Fin n := ⟨i+1, by omega⟩ with hb
    set c : Fin n := ⟨j, by omega⟩ with hc
    set d : Fin n := ⟨j+1, by omega⟩ with hd
    have nac : a ≠ c := by simp only [ha, hc, Ne, Fin.ext_iff]; omega
    have nad : a ≠ d := by simp only [ha, hd, Ne, Fin.ext_iff]; omega
    have nbc : b ≠ c := by simp only [hb, hc, Ne, Fin.ext_iff]; omega
    have nbd : b ≠ d := by simp only [hb, hd, Ne, Fin.ext_iff]; omega
    have lab : a < b := by rw [Fin.lt_def]; simp only [ha, hb]; omega
    have lcd : c < d := by rw [Fin.lt_def]; simp only [hc, hd]; omega
    rw [h.swap_mul rfl, h.swap_mul rfl]
    · congr 1
      ext x
      simp only [Perm.mul_apply, swap_apply_def]
      split_ifs <;> simp_all
    · rwa [swap_inv, swap_apply_of_ne_of_ne nac.symm nbc.symm,
        swap_apply_of_ne_of_ne nad.symm nbd.symm]
    · rwa [swap_inv, swap_apply_of_ne_of_ne nac nad, swap_apply_of_ne_of_ne nbc nbd]
  last := by
    rw [shuf, dite_eq_left (by omega), shuffle_last h (by simp only; omega)]
  step i hi := by
    have h1 : i + 1 < n := by omega
    have h2 : i < n := by omega
    simp only [gen, shuf, h1, h2, dite_true]
    exact shuffle_step h rfl

end assemble

theorem solution : Statement := by
  intro k _ q n H _ _ T h
  have hs : ∀ i : Fin n, shuffle T i = shuf T i := fun i => by simp [shuf]
  constructor
  · intro i j hij
    rw [Ring.lie_def, hs, hs]
    have := j.2
    exact (core h (by omega)).pow_first hij (by omega)
  · intro i j
    rw [Ring.lie_def, hs, hs]
    have h1 := i.2
    have h2 := j.2
    refine (core h (by omega)).pow_second (by omega) (by omega) ?_
    have := Nat.le_ceil (((n : ℚ) - ((j : ℕ) + 1)) / 2)
    have h3 : (n : ℚ) ≤ (j : ℕ) + 1 + 2 * (⌈((n : ℚ) - ((j : ℕ) + 1)) / 2⌉₊ : ℚ) := by linarith
    have h4 : n ≤ j + 1 + 2 * ⌈((n : ℚ) - ((j : ℕ) + 1)) / 2⌉₊ := by exact_mod_cast h3
    omega
