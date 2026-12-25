/-! ### Classical 231 and Knuth's lemma -/

/-- containment of the classical pattern `231` -/
def C231 (w : List ℕ) : Prop := ∃ a b c, List.Sublist [a, b, c] w ∧ c < a ∧ a < b

lemma pair_append {a b : ℕ} {P Q : List ℕ} :
    List.Sublist [a, b] (P ++ Q) ↔ List.Sublist [a, b] P ∨ List.Sublist [a, b] Q ∨ (a ∈ P ∧ b ∈ Q) := by
  constructor
  · intro h
    obtain ⟨l1, l2, h1, h2, h3⟩ := List.sublist_append_iff.1 h
    rcases l1 with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩
    · simp at h1; subst h1; exact Or.inr (Or.inl h3)
    · simp at h1; obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr (Or.inr ⟨by simpa using h2, by simpa using h3⟩)
    · simp at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; exact Or.inl h2
    · simp at h1
  · rintro (h | h | ⟨h1, h2⟩)
    · exact h.trans (List.sublist_append_left _ _)
    · exact h.trans (List.sublist_append_right _ _)
    · exact (List.singleton_sublist.2 h1).append (List.singleton_sublist.2 h2)

lemma pair_cons {a b x : ℕ} {Q : List ℕ} :
    List.Sublist [a, b] (x :: Q) ↔ List.Sublist [a, b] Q ∨ (a = x ∧ b ∈ Q) := by
  have := @pair_append a b [x] Q
  rw [List.singleton_append] at this
  rw [this]
  have h : ¬ List.Sublist [a, b] [x] := fun h => by simpa using h.length_le
  simp [h]

lemma triple_append {a b c : ℕ} {P Q : List ℕ} :
    List.Sublist [a, b, c] (P ++ Q) ↔ List.Sublist [a, b, c] P ∨ List.Sublist [a, b, c] Q ∨
      (a ∈ P ∧ List.Sublist [b, c] Q) ∨ (List.Sublist [a, b] P ∧ c ∈ Q) := by
  constructor
  · intro h
    obtain ⟨l1, l2, h1, h2, h3⟩ := List.sublist_append_iff.1 h
    rcases l1 with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, l⟩⟩⟩⟩
    · simp at h1; subst h1; exact Or.inr (Or.inl h3)
    · simp at h1; obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inl ⟨by simpa using h2, h3⟩))
    · simp at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
      exact Or.inr (Or.inr (Or.inr ⟨h2, by simpa using h3⟩))
    · simp at h1; obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; exact Or.inl h2
    · simp at h1
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.trans (List.sublist_append_left _ _)
    · exact h.trans (List.sublist_append_right _ _)
    · exact (List.singleton_sublist.2 h1).append h2
    · exact h1.append (List.singleton_sublist.2 h2)

lemma triple_cons {a b c x : ℕ} {Q : List ℕ} :
    List.Sublist [a, b, c] (x :: Q) ↔ List.Sublist [a, b, c] Q ∨ (a = x ∧ List.Sublist [b, c] Q) := by
  have := @triple_append a b c [x] Q
  rw [List.singleton_append] at this
  rw [this]
  have h : ¬ List.Sublist [a, b, c] [x] := fun h => by simpa using h.length_le
  have h' : ¬ List.Sublist [a, b] [x] := fun h => by simpa using h.length_le
  simp [h, h']

/-- inserting a letter `x` into a word: where can a new 231 come from -/
lemma C231_insert {P Q : List ℕ} {x : ℕ} :
    C231 (P ++ x :: Q) ↔ C231 (P ++ Q) ∨ (∃ a b, List.Sublist [a, b] P ∧ x < a ∧ a < b) ∨
      (∃ a ∈ P, ∃ c ∈ Q, c < a ∧ a < x) ∨ (∃ b c, List.Sublist [b, c] Q ∧ c < x ∧ x < b) := by
  constructor
  · rintro ⟨a, b, c, h, h1, h2⟩
    rw [triple_append, triple_cons, pair_cons, List.mem_cons] at h
    rcases h with h | (h | ⟨rfl, h⟩) | ⟨h, h' | ⟨rfl, h'⟩⟩ | ⟨h, rfl | h'⟩
    · exact Or.inl ⟨a, b, c, triple_append.2 (Or.inl h), h1, h2⟩
    · exact Or.inl ⟨a, b, c, triple_append.2 (Or.inr (Or.inl h)), h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨b, c, h, h1, h2⟩))
    · exact Or.inl ⟨a, b, c, triple_append.2 (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))), h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, h, c, h', h1, h2⟩))
    · exact Or.inr (Or.inl ⟨a, b, h, h1, h2⟩)
    · exact Or.inl ⟨a, b, c, triple_append.2 (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))), h1, h2⟩
  · rintro (⟨a, b, c, h, h1, h2⟩ | ⟨a, b, h, h1, h2⟩ | ⟨a, h, c, h', h1, h2⟩ | ⟨b, c, h, h1, h2⟩)
    · exact ⟨a, b, c, h.trans ((List.Sublist.refl P).append (List.sublist_cons_self x Q)), h1, h2⟩
    · exact ⟨a, b, x, triple_append.2 (Or.inr (Or.inr (Or.inr ⟨h, by simp⟩))), h1, h2⟩
    · exact ⟨a, x, c, triple_append.2 (Or.inr (Or.inr (Or.inl ⟨h, pair_cons.2 (Or.inr ⟨rfl, h'⟩)⟩))), h1, h2⟩
    · exact ⟨x, b, c, triple_append.2 (Or.inr (Or.inl (triple_cons.2 (Or.inr ⟨rfl, h⟩)))), h1, h2⟩

/-- pops of West's machine on an increasing stack -/
lemma pops21 (x : ℕ) : ∀ s : List ℕ, s.Pairwise (· < ·) → x ∉ s →
    pops Contains21 x s = (s.filter (· < x), s.filter (x < ·)) := by
  intro s
  induction s with
  | nil => intro _ _; simp [pops]
  | cons y s ih =>
    intro hs hx
    rw [List.pairwise_cons] at hs
    simp only [List.mem_cons, not_or] at hx
    rw [pops, ih hs.2 hx.2]
    by_cases h : y < x
    · rw [if_pos ⟨x, y, by simp, h⟩]
      simp [h, not_lt.2 h.le]
    · have hxy : x < y := by omega
      have hall : ∀ z ∈ s, x < z := fun z hz => hxy.trans (hs.1 z hz)
      rw [if_neg]
      · have h1 : s.filter (· < x) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hall z hz; simp; omega
        have h2 : s.filter (x < ·) = s := by
          rw [List.filter_eq_self]; intro z hz; simpa using hall z hz
        simp [h, hxy, h1, h2]
      · rintro ⟨a, b, hab, hlt⟩
        rw [pair_cons, pair_cons, List.mem_cons] at hab
        rcases hab with (hab | ⟨rfl, hab⟩) | ⟨rfl, rfl | hab⟩
        · have := (List.pairwise_iff_forall_sublist.1 hs.2) hab; omega
        · have := hs.1 b hab; omega
        · omega
        · have := hall b hab; omega

lemma knuth_inv : ∀ t : List ℕ, t.Nodup →
    let r := t.foldl (step Contains21) ([], [])
    r.2.Pairwise (· < ·) ∧ (r.1 ++ r.2).Perm t ∧
    (∀ a, a ∈ r.1 ↔ ∃ b, List.Sublist [a, b] t ∧ a < b) ∧
    ((r.1 ++ r.2).Pairwise (· < ·) ↔ ¬ C231 t) := by
  intro t
  induction t using List.reverseRecOn with
  | nil => intro _; simp [C231]
  | append_singleton t x ih =>
    intro hnd
    have hnd' : t.Nodup ∧ x ∉ t := by
      rw [List.nodup_append] at hnd
      exact ⟨hnd.1, fun h => hnd.2.2 x h x (by simp) rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := ih hnd'.1
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set r := t.foldl (step Contains21) ([], [])
    obtain ⟨o, s⟩ := r
    simp only at h1 h2 h3 h4
    have hxs : x ∉ s := fun h => hnd'.2 (h2.subset (by simp [h]))
    have hsp : s = s.filter (· < x) ++ s.filter (x < ·) := by
      clear h2 h3 h4
      induction s with
      | nil => simp
      | cons y s ih2 =>
        rw [List.pairwise_cons] at h1
        simp only [List.mem_cons, not_or] at hxs
        have := ih2 h1.2 hxs.2
        by_cases h : y < x
        · simp only [h, decide_true, List.filter_cons_of_pos, not_lt.2 h.le, decide_false,
            Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.cons_append]
          rw [← this]
        · have hxy : x < y := by omega
          have e1 : s.filter (· < x) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz; have := h1.1 z hz; simp; omega
          rw [e1] at this
          simp only [h, hxy, decide_true, List.filter_cons_of_pos, decide_false,
            Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, e1, List.nil_append]
          rw [List.nil_append] at this
          rw [← this]
    simp only [step, pops21 x s h1 hxs]
    set s1 := s.filter (· < x)
    set s2 := s.filter (x < ·)
    have hm1 : ∀ z, z ∈ s1 ↔ z ∈ s ∧ z < x := by intro z; simp [s1]
    have hm2 : ∀ z, z ∈ s2 ↔ z ∈ s ∧ x < z := by intro z; simp [s2]
    have hmem : ∀ z, z ∈ t ↔ z ∈ o ∨ z ∈ s := by
      intro z; rw [← h2.mem_iff]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => ((hm2 z).1 hz).2, h1.sublist List.filter_sublist⟩
    · have : (o ++ s1 ++ x :: s2).Perm (x :: (o ++ s1 ++ s2)) := List.perm_middle
      refine this.trans ?_
      rw [List.append_assoc, ← hsp]
      exact (List.Perm.cons x h2).trans (List.perm_append_singleton x t).symm
    · intro a
      simp only [pair_append, List.mem_append, hm1, List.mem_singleton]
      have hno : ∀ b, ¬ List.Sublist [a, b] [x] := fun b h => by simpa using h.length_le
      simp only [hno, false_or]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · obtain ⟨b, hb, hb'⟩ := (h3 a).1 h; exact ⟨b, Or.inl hb, hb'⟩
        · exact ⟨x, Or.inr ⟨(hmem a).2 (Or.inr h), rfl⟩, h'⟩
      · rintro ⟨b, h | ⟨h, rfl⟩, h'⟩
        · exact Or.inl ((h3 a).2 ⟨b, h, h'⟩)
        · rcases (hmem a).1 h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, h'⟩
    · have e : C231 (t ++ [x]) ↔ C231 t ∨ ∃ a ∈ o, x < a := by
        rw [C231_insert]
        simp only [List.append_nil, List.not_mem_nil, false_and, exists_false, and_false, false_or,
          List.sublist_nil, List.cons_ne_nil, or_false]
        constructor
        · rintro (h | ⟨a, b, h, h', h''⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, (h3 a).2 ⟨b, h, h''⟩, h'⟩
        · rintro (h | ⟨a, h, h'⟩)
          · exact Or.inl h
          · obtain ⟨b, hb, hb'⟩ := (h3 a).1 h
            exact Or.inr ⟨a, b, hb, h', hb'⟩
      rw [e, not_or, ← h4]
      have hs1 : ∀ z ∈ s1, z < x := fun z hz => ((hm1 z).1 hz).2
      have hs2 : ∀ z ∈ s2, x < z := fun z hz => ((hm2 z).1 hz).2
      have hox : ∀ z ∈ o, z ≠ x := fun z hz h => hnd'.2 (h ▸ (hmem z).2 (Or.inl hz))
      constructor
      · intro h
        constructor
        · rw [hsp, ← List.append_assoc]
          exact h.sublist ((List.Sublist.refl _).append (List.sublist_cons_self _ _))
        · rintro ⟨a, ha, hxa⟩
          have := (List.pairwise_append.1 h).2.2 a (by simp [ha]) x (by simp)
          omega
      · rintro ⟨h, h'⟩
        rw [hsp, ← List.append_assoc, List.pairwise_append] at h
        rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨h.1, ⟨hs2, h.2.1⟩, ?_⟩
        intro a ha b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · rcases List.mem_append.1 ha with ha | ha
          · have := hox a ha
            by_contra hc
            exact h' ⟨a, ha, by omega⟩
          · exact hs1 a ha
        · exact h.2.2 a ha b hb

/-- Knuth's lemma -/
lemma knuth {n : ℕ} {t : List ℕ} (ht : t.Perm (List.range' 1 n)) :
    stackSort Contains21 t = List.range' 1 n ↔ ¬ C231 t := by
  have hnd : t.Nodup := ht.nodup_iff.2 (List.nodup_range' ..)
  obtain ⟨-, h2, -, h4⟩ := knuth_inv t hnd
  rw [← h4]
  constructor
  · intro h
    change (stackSort Contains21 t).Pairwise (· < ·)
    rw [h]; exact List.pairwise_lt_range' ..
  · intro h
    exact (h2.trans ht).eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1 (by omega)) h
      (List.pairwise_lt_range' ..)

