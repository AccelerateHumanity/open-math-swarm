section labels
variable {M : ℕ}

/-- clockwise position -/
def clock (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = M ∨ up j = true then j.val else 2 * M - j.val

/-- smaller diagonal -/
def IsSmaller (up : Fin (M + 1) → Bool) (p q r s : Fin (M + 1)) : Prop :=
  ∃ a b : Fin (M + 1), (a = p ∨ a = q ∨ a = r ∨ a = s) ∧ (b = p ∨ b = q ∨ b = r ∨ b = s) ∧ a < b ∧
    (∀ c, (c = p ∨ c = q ∨ c = r ∨ c = s) → c = a ∨ c = b ∨ b < c) ∧
    if up b = true then b = p ∨ b = r else a = p ∨ a = r

lemma clock_inj (up : Fin (M + 1) → Bool) : Function.Injective (clock up) := by
  intro a b h
  have := a.isLt; have := b.isLt
  unfold clock at h
  ext
  split_ifs at h <;> omega

lemma clock_cases (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    ((j.val = 0 ∨ j.val = M ∨ up j = true) ∧ clock up j = j.val ∧ j.val ≤ M) ∨
    (up j = false ∧ 0 < j.val ∧ j.val < M ∧ clock up j = 2 * M - j.val) := by
  have := j.isLt
  unfold clock
  by_cases h : j.val = 0 ∨ j.val = M ∨ up j = true
  · left; rw [ite_eq_left h]; exact ⟨h, rfl, by omega⟩
  · right; rw [ite_eq_right h]; push Not at h
    exact ⟨by simpa using h.2.2, by omega, by omega, rfl⟩

/-- the vertex `j` is on the sweeping path at time `i` -/
def OnPath (up : Fin (M + 1) → Bool) (i : ℕ) (j : Fin (M + 1)) : Prop :=
  j.val = 0 ∨ j.val = M ∨ (up j = true ∧ j.val ≤ i) ∨ (up j = false ∧ i < j.val)

/-- least element of the Cambrian lattice -/
def E0 (up : Fin (M + 1) → Bool) (p q : Fin (M + 1)) : Prop :=
  p ≠ q ∧ ∃ i, i < M ∧ OnPath up i p ∧ OnPath up i q ∧
    ∀ z, OnPath up i z → ¬ (p.val < z.val ∧ z.val < q.val) ∧ ¬ (q.val < z.val ∧ z.val < p.val)

lemma E0_symm (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (h : E0 up p q) : E0 up q p := by
  obtain ⟨h1, i, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, i, h2, h4, h3, fun z hz => (h5 z hz).symm⟩

set_option maxHeartbeats 4000000 in
lemma E0_nc_aux (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)} (hpq : p.val < q.val)
    (hrs : r.val < s.val) (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  obtain ⟨-, i, h2, h3, h4, h5⟩ := h
  obtain ⟨-, j, h2', h3', h4', h5'⟩ := h'
  have a1 := (h5 r); have a2 := (h5 s)
  have a3 := (h5' p); have a4 := (h5' q)
  clear h5 h5'
  intro hc
  have hc := cross_lin hc
  have := p.isLt; have := q.isLt; have := r.isLt; have := s.isLt
  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  unfold OnPath at *
  cases hp : up p <;> cases hq : up q <;> cases hr : up r <;> cases hs : up s <;>
    simp only [hp, hq, hr, hs, or_true, or_false, true_and, false_and, false_or,
      Bool.false_eq_true, reduceCtorEq] at * <;> omega

lemma E0_nc (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  have hpq : p.val ≠ q.val := fun e => h.1 (Fin.ext e)
  have hrs : r.val ≠ s.val := fun e => h'.1 (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hrs with h2 | h2
  · exact E0_nc_aux up h1 h2 h h'
  · exact fun hc => E0_nc_aux up h1 h2 h (E0_symm up h') (cross_swap hc)
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) h'
      (cross_symm (cross_swap (cross_symm hc)))
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) (E0_symm up h')
      (cross_symm (cross_swap (cross_symm (cross_swap hc))))

/-- last upper vertex (or `0`) with a property -/
lemma last_up (up : Fin (M + 1) → Bool) (n : ℕ) (hn : 0 < n) : ∃ U : Fin (M + 1),
    (U.val = 0 ∨ up U = true) ∧ U.val < n ∧
    ∀ z : Fin (M + 1), (z.val = 0 ∨ up z = true) → z.val < n → z.val ≤ U.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = 0 ∨ up z = true) ∧ z.val < n)
    (fun z => z.val) ⟨0, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma first_low (up : Fin (M + 1) → Bool) (n : ℕ) (hn : n < M) : ∃ L : Fin (M + 1),
    (L.val = M ∨ up L = false) ∧ n < L.val ∧
    ∀ z : Fin (M + 1), (z.val = M ∨ up z = false) → n < z.val → L.val ≤ z.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = M ∨ up z = false) ∧ n < z.val)
    (fun z => z.val) ⟨Fin.last M, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

set_option maxHeartbeats 4000000 in
lemma E0_max_aux (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (hpq : p.val < q.val)
    (H : ∀ r s, E0 up r s → ¬ Cross (clock up) p q r s) : E0 up p q := by
  have hpM := p.isLt; have hqM := q.isLt
  have hne : p ≠ q := fun e => by rw [e] at hpq; omega
  by_cases hq : up q = true ∧ q.val < M
  · obtain ⟨U, u1, u2, u3⟩ := last_up up q.val (by omega)
    obtain ⟨L, l1, l2, l3⟩ := first_low up q.val hq.2
    have hUL : E0 up U L := by
      refine ⟨fun e => by rw [e] at u2; omega, q.val - 1, by omega, ?_, ?_, fun z hz => ?_⟩
      · rcases u1 with u1 | u1
        · exact Or.inl u1
        · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
      · rcases l1 with l1 | l1
        · exact Or.inr (Or.inl l1)
        · exact Or.inr (Or.inr (Or.inr ⟨l1, by omega⟩))
      · have a1 := u3 z; have a2 := l3 z
        have a3 : z.val = q.val → up z = true := fun e => by rw [Fin.ext e]; exact hq.1
        rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;> simp only [hz, true_or, or_true, true_implies] at * <;> try omega
        · have : z.val ≠ q.val := fun e => by simp at a3; exact a3 e
          omega
    have hUp : U = p := by
      by_contra hc
      have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
      have a1 := u3 p
      have cp := clock_cases up p; have cq := clock_cases up q
      have cr := clock_cases up U; have cs := clock_cases up L
      have hq1 := hq.1
      refine H U L hUL (cross_of ?_)
      clear H hUL u3 l3
      cases hp : up p <;> cases hl : up L <;> cases hu : up U <;>
        simp only [hq1, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
          Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 l1 <;> omega
    subst hUp
    refine ⟨hne, q.val, hq.2, ?_, Or.inr (Or.inr (Or.inl ⟨hq.1, le_refl _⟩)), fun z hz => ?_⟩
    · rcases u1 with u1 | u1
      · exact Or.inl u1
      · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
    · have a1 := u3 z
      rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;> simp only [hz, true_or, or_true, true_implies] at * <;> omega
  · have hq' : q.val = M ∨ up q = false := by
      by_cases h : q.val = M
      · exact Or.inl h
      · right; by_contra h'; exact hq ⟨by simpa using h', by omega⟩
    have onq : ∀ i, i < q.val → OnPath up i q := fun i hi => by
      rcases hq' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨h, hi⟩))
    by_cases hz : ∃ z : Fin (M + 1), up z = false ∧ p.val < z.val ∧ z.val < q.val
    · classical
      obtain ⟨z, h1, h2⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z : Fin (M + 1) => up z = false ∧ p.val < z.val ∧ z.val < q.val)
        (fun z => z.val) (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨U, u1, u2, u3⟩ := last_up up z.val (by omega)
      have hUz : E0 up U z := by
        refine ⟨fun e => by rw [e] at u2; omega, z.val - 1, by omega, ?_,
          Or.inr (Or.inr (Or.inr ⟨h1.1, by omega⟩)), fun w hw => ?_⟩
        · rcases u1 with u1 | u1
          · exact Or.inl u1
          · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
        · have a1 := u3 w
          rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩ <;> simp only [hw, true_or, or_true, true_implies] at * <;> omega
      have hUp : U = p := by
        by_contra hc
        have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
        have a1 := u3 p
        have cp := clock_cases up p; have cq := clock_cases up q
        have cr := clock_cases up U; have cs := clock_cases up z
        obtain ⟨h11, h12, h13⟩ := h1
        refine H U z hUz (cross_of ?_)
        clear H hUz u3 h2 onq hz hq
        cases hp : up p <;> cases hl : up q <;> cases hu : up U <;>
          simp only [h11, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
            Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 hq' <;> omega
      subst hUp
      refine ⟨hne, z.val, by omega, ?_, onq _ h1.2.2, fun w hw => ?_⟩
      · rcases u1 with u1 | u1
        · exact Or.inl u1
        · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
      · have a1 := u3 w
        have a2 := h2 w
        have a3 : w.val = z.val → up w = false := fun e => by rw [Fin.ext e]; exact h1.1
        rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · omega
        · omega
        · have : w.val ≠ z.val := fun e => by rw [a3 e] at hw; cases hw
          have := a1 (Or.inr hw)
          omega
        · by_contra hc
          have := a2 ⟨hw, by omega, by omega⟩
          omega
    · push Not at hz
      by_cases hp : p.val = 0 ∨ up p = true
      · refine ⟨hne, p.val, by omega, ?_, onq _ hpq, fun w hw => ?_⟩
        · rcases hp with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl ⟨h, le_refl _⟩))
        · have a1 := hz w
          rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
          · omega
          · omega
          · omega
          · have := a1 hw; omega
      · push Not at hp
        have hp2 : up p = false := by simpa using hp.2
        refine ⟨hne, p.val - 1, by omega, Or.inr (Or.inr (Or.inr ⟨hp2, by omega⟩)),
          onq _ (by omega), fun w hw => ?_⟩
        have a1 := hz w
        rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · omega
        · omega
        · omega
        · have := a1 hw; omega

lemma E0_tri (up : Fin (M + 1) → Bool) : IsTri (clock up) (E0 up) := by
  refine ⟨fun p q h => E0_symm up h, fun p h => h.1 rfl, fun p q r s h h' => E0_nc up h h', ?_⟩
  intro p q hne H
  have hpq : p.val ≠ q.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact E0_max_aux up h H
  · exact E0_symm up (E0_max_aux up h fun r s h1 h2 =>
      H r s h1 (cross_symm (cross_swap (cross_symm h2))))

lemma E0_rev (up : Fin (M + 1) → Bool)
    (hup : ∀ j : Fin (M + 1), j.val ≠ 0 → j.val ≠ M → up j.rev = !up j) : Inv Fin.rev (E0 up) := by
  have h1 : ∀ i, i < M → ∀ j, OnPath up i j → OnPath up (M - 1 - i) j.rev := by
    intro i hi j hj
    have := j.isLt
    have e : j.rev.val = M - j.val := by rw [Fin.val_rev]; omega
    unfold OnPath at *
    by_cases c1 : j.val = 0
    · omega
    by_cases c2 : j.val = M
    · omega
    rw [hup j c1 c2]
    rcases hj with hj | hj | ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · omega
    · omega
    · rw [hj]; right; right; right; exact ⟨rfl, by omega⟩
    · rw [hj]; right; right; left; exact ⟨rfl, by omega⟩
  have h2 : ∀ p q, E0 up p q → E0 up p.rev q.rev := by
    rintro p q ⟨h, i, hi, hp, hq, hz⟩
    refine ⟨fun e => h (Fin.rev_injective e), M - 1 - i, by omega, h1 i hi p hp, h1 i hi q hq,
      fun z hz' => ?_⟩
    have := h1 _ (by omega) z hz'
    rw [show M - 1 - (M - 1 - i) = i by omega] at this
    have := hz _ this
    have := p.isLt; have := q.isLt; have := z.isLt
    simp only [Fin.val_rev] at *
    omega
  intro p q
  refine ⟨fun h => ?_, h2 p q⟩
  have := h2 _ _ h
  rwa [Fin.rev_rev, Fin.rev_rev] at this

set_option maxHeartbeats 4000000 in
lemma smaller_wit (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (hQ : Quad (clock up) p q r s) (h : IsSmaller up p q r s) : Wit (clock up) (E0 up) p q r s := by
  obtain ⟨a, b, ha, hb, hab, hmin, hif⟩ := h
  have hne := quad_ne hQ
  have hab : a.val < b.val := hab
  have hbM : b.val < M := by
    -- there are two more vertices
    have : ∃ c, (c = p ∨ c = q ∨ c = r ∨ c = s) ∧ c ≠ a ∧ c ≠ b := by
      by_contra hc; push Not at hc
      have h1 := hc p (by tauto); have h2 := hc q (by tauto); have h3 := hc r (by tauto)
      grind
    obtain ⟨c, h1, h2, h3⟩ := this
    have := (hmin c h1).resolve_left h2 |>.resolve_left h3
    have := c.isLt
    have : b.val < c.val := by assumption
    omega
  obtain ⟨U, u1, u2, u3⟩ := last_up up (b.val + 1) (by omega)
  obtain ⟨L, l1, l2, l3⟩ := first_low up b.val hbM
  have hUL : E0 up U L := by
    refine ⟨fun e => by rw [e] at u2; omega, b.val, hbM, ?_, ?_, fun z hz => ?_⟩
    · rcases u1 with u1 | u1
      · exact Or.inl u1
      · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
    · rcases l1 with l1 | l1
      · exact Or.inr (Or.inl l1)
      · exact Or.inr (Or.inr (Or.inr ⟨l1, by omega⟩))
    · have a1 := u3 z; have a2 := l3 z
      rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩
      · omega
      · have := a2 (Or.inl hz); omega
      · have := a1 (Or.inr hz); omega
      · have := a2 (Or.inr hz); omega
  suffices hs : (Ico' (clock up) p q U ∧ Ico' (clock up) r s L) ∨
      (Ico' (clock up) p q L ∧ Ico' (clock up) r s U) by
    rcases hs with hs | hs
    · exact ⟨U, L, hUL, hs⟩
    · exact ⟨L, U, E0_symm up hUL, hs⟩
  have cU := clock_cases up U; have cL := clock_cases up L
  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  have ub : up b = true → U = b := fun h => by
    have := u3 b (Or.inr h) (by omega); exact Fin.ext (by omega)
  have mp := hmin p (by tauto); have mq := hmin q (by tauto)
  have mr := hmin r (by tauto); have ms := hmin s (by tauto)
  have lp := l3 p; have lq := l3 q; have lr := l3 r; have ls := l3 s
  have ua := u3 a
  clear hmin u3 l3 hUL
  cases hub : up b
  · rw [hub] at hif
    simp only [Bool.false_eq_true, if_false] at hif
    rcases hif with rfl | rfl
    · left
      sorry
    · right
      sorry
  · have := ub hub
    subst this
    rw [hub] at hif
    simp only [if_true] at hif
    rcases hif with rfl | rfl
    · left
      sorry
    · right
      sorry

end labels
