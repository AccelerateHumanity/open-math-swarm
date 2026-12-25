import Mathlib
namespace Swarm

/-- `w`, read from left to right, contains the classical pattern `21`:
some letter is followed (not necessarily immediately) by a smaller one. -/
def Contains21 (w : List ℕ) : Prop := ∃ a b, List.Sublist [a, b] w ∧ b < a

/-- `w`, read from left to right, contains the vincular pattern `231` in which the letters playing
the roles of `2` and `3` are required to be adjacent (the pattern "231 with 23 underlined"):
there are adjacent letters `a, b` of `w` and a letter `c` further right with `c < a < b`. -/
def ContainsVinc231 (w : List ℕ) : Prop :=
  ∃ (u v : List ℕ) (a b c : ℕ), w = u ++ a :: b :: v ∧ c ∈ v ∧ c < a ∧ a < b

open Classical in
/-- The pops made before `x` is pushed on the stack `s` (written from top to bottom), when the stack
has to avoid the pattern whose containment predicate is `bad`: as long as the stack
with `x` on top would contain the pattern, the top of the stack is popped.
Returns the popped letters in the order in which they are popped, and the remaining stack. -/
noncomputable def pops (bad : List ℕ → Prop) (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | y :: s => if bad (x :: y :: s) then (y :: (pops bad x s).1, (pops bad x s).2) else ([], y :: s)

/-- One step of the machine on a state `(output so far, stack from top to bottom)`:
the popped letters go to the output, then the next input letter `x` is pushed. -/
noncomputable def step (bad : List ℕ → Prop) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  (st.1 ++ (pops bad x st.2).1, x :: (pops bad x st.2).2)

/-- The stack-sorting map with a stack avoiding the given pattern: read the word `t` from
left to right, and at the end pop the whole stack, from top to bottom, to the output. -/
noncomputable def stackSort (bad : List ℕ → Prop) (t : List ℕ) : List ℕ :=
  (t.foldl (step bad) ([], [])).1 ++ (t.foldl (step bad) ([], [])).2

/-- The one-line word `π(1) π(2) ⋯ π(n)` of a permutation, with letters `1, ..., n`. -/
def word {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (π i : ℕ) + 1

/-- `Sort_n(SC_σ)` for `σ = 231` with `23` underlined: the permutations of `{1, ..., n}` sent to the
identity `1 2 ⋯ n` by `s ∘ SC_σ`, where `s = SC_21` is West's stack-sorting map. -/
def SortClass (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π | stackSort Contains21 (stackSort ContainsVinc231 (word π)) = List.range' 1 n}

/-- Conjecture 3.30 of W. Zhao, "Stack-sorting with Stacks Avoiding Vincular Patterns"
(arXiv:2410.17057): for `n ≥ 1`, the sorting class `Sort_n(SC_σ)`, for `σ = 231` with `23`
underlined, has `S_{n-1}` elements, where `S_0, S_1, S_2, ... = 1, 2, 6, 22, 90, ...` are the
large Schröder numbers (OEIS A006318). -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.card (SortClass n) = Nat.largeSchroder (n - 1)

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
    · rw [ite_eq_left ⟨x, y, by simp, h⟩]
      simp [h, not_lt.2 h.le]
    · have hxy : x < y := by omega
      have hall : ∀ z ∈ s, x < z := fun z hz => hxy.trans (hs.1 z hz)
      rw [ite_eq_right]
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
      clear h2 h3 h4 ih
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
        simp only [List.append_nil, List.not_mem_nil, false_and, exists_false, and_false,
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

/-! ### The machine with the vincular pattern -/

lemma vinc_C231 {w : List ℕ} (h : ContainsVinc231 w) : C231 w := by
  obtain ⟨u, v, a, b, c, rfl, hc, h1, h2⟩ := h
  refine ⟨a, b, c, ?_, h1, h2⟩
  have : List.Sublist [a, b, c] (a :: b :: v) :=
    ((List.singleton_sublist.2 hc).cons_cons b).cons_cons a
  exact this.trans (List.sublist_append_right _ _)

lemma vinc_cons {x : ℕ} {w : List ℕ} (h : ContainsVinc231 (x :: w)) :
    (∃ b v c, w = b :: v ∧ c ∈ v ∧ c < x ∧ x < b) ∨ ContainsVinc231 w := by
  obtain ⟨u, v, a, b, c, h, hc, h1, h2⟩ := h
  rcases u with _ | ⟨y, u⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨b, v, c, rfl, hc, h1, h2⟩
  · simp at h; obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨u, v, a, b, c, rfl, hc, h1, h2⟩

lemma C231_map {g : ℕ → ℕ} (hg : StrictMono g) (w : List ℕ) : C231 (w.map g) ↔ C231 w := by
  constructor
  · rintro ⟨a, b, c, h, h1, h2⟩
    obtain ⟨l, hl, he⟩ := List.sublist_map_iff.1 h
    rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, l⟩⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨p, q, r, hl, hg.lt_iff_lt.1 h1, hg.lt_iff_lt.1 h2⟩
  · rintro ⟨a, b, c, h, h1, h2⟩
    exact ⟨g a, g b, g c, h.map g, hg h1, hg h2⟩

lemma vinc_map {g : ℕ → ℕ} (hg : StrictMono g) (w : List ℕ) :
    ContainsVinc231 (w.map g) ↔ ContainsVinc231 w := by
  constructor
  · rintro ⟨u, v, a, b, c, h, hc, h1, h2⟩
    obtain ⟨u', w', rfl, rfl, h3⟩ := List.map_eq_append_iff.1 h
    obtain ⟨a', w'', rfl, rfl, h4⟩ := List.map_eq_cons_iff.1 h3
    obtain ⟨b', v', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h4
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨u', v', a', b', c', rfl, hc', hg.lt_iff_lt.1 h1, hg.lt_iff_lt.1 h2⟩
  · rintro ⟨u, v, a, b, c, rfl, hc, h1, h2⟩
    exact ⟨u.map g, v.map g, g a, g b, g c, by simp, List.mem_map_of_mem hc, hg h1, hg h2⟩

lemma pops_map {g : ℕ → ℕ} (hg : StrictMono g) (x : ℕ) (s : List ℕ) :
    pops ContainsVinc231 (g x) (s.map g) =
      ((pops ContainsVinc231 x s).1.map g, (pops ContainsVinc231 x s).2.map g) := by
  induction s with
  | nil => simp [pops]
  | cons y s ih =>
    rw [List.map_cons, pops, pops, ih]
    have : ContainsVinc231 (g x :: g y :: s.map g) ↔ ContainsVinc231 (x :: y :: s) := by
      simpa using vinc_map hg (x :: y :: s)
    by_cases h : ContainsVinc231 (x :: y :: s)
    · rw [ite_eq_left (this.2 h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h]; simp

lemma pops_append (bad : List ℕ → Prop) (x : ℕ) (s : List ℕ) :
    (pops bad x s).1 ++ (pops bad x s).2 = s := by
  induction s with
  | nil => simp [pops]
  | cons y s ih => rw [pops]; split <;> simp [ih]

/-- the state of the machine after reading `t` -/
noncomputable def run (t : List ℕ) : List ℕ × List ℕ := t.foldl (step ContainsVinc231) ([], [])

lemma run_snoc (t : List ℕ) (x : ℕ) : run (t ++ [x]) = step ContainsVinc231 (run t) x := by
  simp [run]

lemma run_map {g : ℕ → ℕ} (hg : StrictMono g) (t : List ℕ) :
    run (t.map g) = ((run t).1.map g, (run t).2.map g) := by
  induction t using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton t x ih =>
    rw [List.map_append, List.map_singleton, run_snoc, run_snoc, ih]
    simp [step, pops_map hg]

/-- the word `t` is good: its image avoids 231 -/
def G (t : List ℕ) : Prop := ¬ C231 (stackSort ContainsVinc231 t)

lemma stackSort_map {g : ℕ → ℕ} (hg : StrictMono g) (t : List ℕ) :
    stackSort ContainsVinc231 (t.map g) = (stackSort ContainsVinc231 t).map g := by
  change (run (t.map g)).1 ++ (run (t.map g)).2 = ((run t).1 ++ (run t).2).map g
  rw [run_map hg]; simp

lemma stackSort_perm (t : List ℕ) : (stackSort ContainsVinc231 t).Perm t := by
  change ((run t).1 ++ (run t).2).Perm t
  induction t using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton t x ih =>
    rw [run_snoc]
    simp only [step]
    refine List.perm_middle.trans ?_
    rw [List.append_assoc, pops_append]
    exact (List.Perm.cons x ih).trans (List.perm_append_singleton x t).symm

/-- make room for the value `x` -/
def sh (x v : ℕ) : ℕ := if v < x then v else v + 1

lemma sh_mono (x : ℕ) : StrictMono (sh x) := by
  intro a b h; unfold sh; split <;> split <;> omega

/-- insert a new last letter of relative value `x` -/
def ins (x : ℕ) (t : List ℕ) : List ℕ := t.map (sh x) ++ [x]

lemma ins_perm {N x : ℕ} {t : List ℕ} (ht : t.Perm (List.range N)) (hx : x ≤ N) :
    (ins x t).Perm (List.range (N + 1)) := by
  have hnd : t.Nodup := ht.nodup_iff.2 List.nodup_range
  have hx' : x ∉ t.map (sh x) := by
    intro h; obtain ⟨v, -, hv⟩ := List.mem_map.1 h
    unfold sh at hv; split at hv <;> omega
  have hnd' : (ins x t).Nodup := by
    unfold ins
    rw [List.nodup_append]
    refine ⟨hnd.map (sh_mono x).injective, by simp, ?_⟩
    intro a ha b hb hab
    simp at hb; subst hb; subst hab; exact hx' ha
  rw [List.perm_ext_iff_of_nodup hnd' List.nodup_range]
  intro v
  simp only [ins, List.mem_append, List.mem_map, List.mem_singleton, List.mem_range, ht.mem_iff]
  constructor
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · unfold sh; split <;> omega
    · omega
  · intro hv
    rcases lt_trichotomy v x with h | h | h
    · exact Or.inl ⟨v, by omega, by simp [sh, h]⟩
    · exact Or.inr h
    · refine Or.inl ⟨v - 1, by omega, ?_⟩
      unfold sh; split <;> omega

lemma run_ins (x : ℕ) (t : List ℕ) :
    run (ins x t) = step ContainsVinc231 ((run t).1.map (sh x), (run t).2.map (sh x)) x := by
  rw [ins, run_snoc, run_map (sh_mono x)]

lemma G_of_ins {x : ℕ} {t : List ℕ} (h : G (ins x t)) : G t := by
  intro hc
  apply h
  change C231 ((run (ins x t)).1 ++ (run (ins x t)).2)
  rw [run_ins]
  simp only [step]
  rw [C231_insert]
  left
  rw [List.append_assoc, pops_append, ← List.map_append, C231_map (sh_mono x)]
  exact hc

/-- the condition for the value `x > 0` to be insertable -/
def Cond (out R : List ℕ) (x : ℕ) : Prop :=
  (∀ o ∈ out, x ≤ o) ∧ ∀ c a, List.Sublist [c, a] R → a < x → ¬ x ≤ c

/-- description of the state of a good word `t` on the letters `0, ..., N-1` -/
structure St (N : ℕ) (t out D R : List ℕ) : Prop where
  run_eq : run t = (out, D ++ 0 :: R)
  perm : t.Perm (List.range N)
  good : G t

namespace St
variable {N : ℕ} {t out D R : List ℕ}

lemma good' (h : St N t out D R) : ¬ C231 (out ++ (D ++ 0 :: R)) := by
  have := h.good
  change ¬ C231 ((run t).1 ++ (run t).2) at this
  rwa [h.run_eq] at this

lemma perm' (h : St N t out D R) : (out ++ (D ++ 0 :: R)).Perm (List.range N) := by
  have := stackSort_perm t
  change ((run t).1 ++ (run t).2).Perm t at this
  rw [h.run_eq] at this
  exact this.trans h.perm

lemma nodup (h : St N t out D R) : (out ++ (D ++ 0 :: R)).Nodup :=
  h.perm'.nodup_iff.2 List.nodup_range

lemma novinc (h : St N t out D R) : ¬ ContainsVinc231 (D ++ 0 :: R) := by
  intro hv
  obtain ⟨a, b, c, h1, h2⟩ := vinc_C231 hv
  exact h.good' ⟨a, b, c, h1.trans (List.sublist_append_right _ _), h2⟩

lemma out_pos (h : St N t out D R) : ∀ o ∈ out, 0 < o := by
  intro o ho
  rcases Nat.eq_zero_or_pos o with rfl | h'
  · exact absurd rfl ((List.nodup_append.1 h.nodup).2.2 0 ho 0 (by simp))
  · exact h'

lemma D_pos (h : St N t out D R) : ∀ d ∈ D, 0 < d := by
  intro o ho
  rcases Nat.eq_zero_or_pos o with rfl | h'
  · exact absurd rfl ((List.nodup_append.1 (List.nodup_append.1 h.nodup).2.1).2.2 0 ho 0 (by simp))
  · exact h'

lemma D_lt (h : St N t out D R) : ∀ d ∈ D, d < N := by
  intro d hd
  have := h.perm'.subset (a := d) (by simp [hd])
  simpa using this

lemma D_desc (h : St N t out D R) : D.Pairwise (· > ·) := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have hn : a ≠ b := by
    have := (List.nodup_append.1 (List.nodup_append.1 h.nodup).2.1).1.sublist hab
    simpa using this
  by_contra hc
  refine h.good' ⟨a, b, 0, ?_, h.D_pos a (hab.subset (by simp)), by omega⟩
  exact (hab.append (List.singleton_sublist.2 (by simp : 0 ∈ 0 :: R))).trans
    (List.sublist_append_right _ _)

end St

lemma pops_zero {s : List ℕ} (h : ¬ ContainsVinc231 s) :
    pops ContainsVinc231 0 s = ([], s) := by
  rcases s with _ | ⟨y, s⟩
  · simp [pops]
  · rw [pops, ite_eq_right]
    intro h'
    rcases vinc_cons h' with ⟨b, v, c, -, -, h1, -⟩ | h'
    · omega
    · exact h h'

lemma pops_pos {x : ℕ} (hx : 0 < x) (R : List ℕ) : ∀ D : List ℕ, D.Pairwise (· > ·) →
    x ∉ D → ¬ ContainsVinc231 (D ++ 0 :: R) →
    pops ContainsVinc231 x (D ++ 0 :: R) = (D.filter (x < ·), D.filter (· < x) ++ 0 :: R) := by
  intro D
  induction D with
  | nil =>
    intro _ _ h
    simp only [List.nil_append, List.filter_nil] at *
    rw [pops, ite_eq_right]
    intro h'
    rcases vinc_cons h' with ⟨b, v, c, he, -, -, h1⟩ | h'
    · simp at he; omega
    · exact h h'
  | cons d D ih =>
    intro hD hxD h
    rw [List.pairwise_cons] at hD
    simp only [List.mem_cons, not_or] at hxD
    have h2 : ¬ ContainsVinc231 (D ++ 0 :: R) := by
      rintro ⟨u, v, a, b, c, he, h'⟩
      exact h ⟨d :: u, v, a, b, c, by simp [he], h'⟩
    rw [List.cons_append, pops, ih hD.2 hxD.2 h2]
    by_cases hd : x < d
    · rw [ite_eq_left]
      · simp [hd, not_lt.2 hd.le]
      · exact ⟨[], D ++ 0 :: R, x, d, 0, rfl, by simp, hx, hd⟩
    · have hd' : d < x := by omega
      rw [ite_eq_right]
      · have e1 : D.filter (x < ·) = [] := by
          rw [List.filter_eq_nil_iff]; intro z hz; have := hD.1 z hz; simp; omega
        have e2 : D.filter (· < x) = D := by
          rw [List.filter_eq_self]; intro z hz; have := hD.1 z hz; simp; omega
        simp [hd, hd', e1, e2]
      · intro h'
        rcases vinc_cons h' with ⟨b, v, c, he, -, -, h1⟩ | h'
        · simp at he; omega
        · exact h h'

lemma st_zero {N : ℕ} {t out D R : List ℕ} (h : St N t out D R) :
    St (N + 1) (ins 0 t) (out.map (sh 0)) [] ((D ++ 0 :: R).map (sh 0)) := by
  have hr : run (ins 0 t) = (out.map (sh 0), [] ++ 0 :: (D ++ 0 :: R).map (sh 0)) := by
    rw [run_ins, h.run_eq]
    simp only [step]
    rw [pops_zero]
    · simp
    · rw [vinc_map (sh_mono 0)]; exact h.novinc
  refine ⟨hr, ins_perm h.perm (Nat.zero_le _), ?_⟩
  change ¬ C231 ((run (ins 0 t)).1 ++ (run (ins 0 t)).2)
  rw [hr]
  simp only [List.nil_append]
  rw [C231_insert, ← List.map_append, C231_map (sh_mono 0)]
  rintro (hc | ⟨a, b, hab, h1, h2⟩ | ⟨a, -, c, -, -, h1⟩ | ⟨b, c, -, h1, -⟩)
  · exact h.good' hc
  · apply h.good'
    rw [← C231_map (sh_mono 0), List.map_append]
    refine ⟨a, b, sh 0 0, hab.append (List.singleton_sublist.2
      (List.mem_map_of_mem (by simp))), ?_, h2⟩
    have := h.out_pos
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hab.subset (by simp : a ∈ [a, b]))
    exact sh_mono 0 (this o ho)
  · omega
  · omega

lemma desc_split (x : ℕ) : ∀ D : List ℕ, D.Pairwise (· > ·) →
    D = D.filter (x ≤ ·) ++ D.filter (· < x) := by
  intro D
  induction D with
  | nil => simp
  | cons d D ih =>
    intro h
    rw [List.pairwise_cons] at h
    by_cases hd : x ≤ d
    · have := ih h.2
      simp only [hd, not_lt.2 hd, decide_true, List.filter_cons_of_pos, decide_false,
        Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, List.cons_append]
      rw [← this]
    · have hd' : d < x := by omega
      have e1 : D.filter (x ≤ ·) = [] := by
        rw [List.filter_eq_nil_iff]; intro z hz; have := h.1 z hz; simp; omega
      have e2 : D.filter (· < x) = D := by
        rw [List.filter_eq_self]; intro z hz; have := h.1 z hz; simp; omega
      simp [hd, hd', e1, e2]

lemma run_pos {N x : ℕ} {t out D R : List ℕ} (h : St N t out D R) (hx : 0 < x) :
    run (ins x t) = (out.map (sh x) ++ (D.filter (x ≤ ·)).map (sh x),
      (x :: D.filter (· < x)) ++ 0 :: R.map (sh x)) := by
  rw [run_ins, h.run_eq]
  have e0 : (D ++ 0 :: R).map (sh x) = D.map (sh x) ++ 0 :: R.map (sh x) := by simp [sh, hx]
  simp only [step]
  rw [e0, pops_pos hx]
  · have e1 : (D.map (sh x)).filter (x < ·) = (D.filter (x ≤ ·)).map (sh x) := by
      rw [List.filter_map]; congr 1; apply List.filter_congr
      intro v _; simp only [Function.comp, decide_eq_decide]; unfold sh; split <;> omega
    have e2 : (D.map (sh x)).filter (· < x) = D.filter (· < x) := by
      rw [List.filter_map]
      have : D.filter ((fun v => decide (v < x)) ∘ sh x) = D.filter (· < x) := by
        apply List.filter_congr
        intro v _; simp only [Function.comp, decide_eq_decide]; unfold sh; split <;> omega
      rw [this]
      conv_rhs => rw [← List.map_id (D.filter (· < x))]
      apply List.map_congr_left
      intro v hv
      have : v < x := by simpa using (List.mem_filter.1 hv).2
      simp [sh, this]
    rw [e1, e2]; simp
  · rw [List.pairwise_map]
    exact h.D_desc.imp (fun hab => sh_mono x hab)
  · intro hm; obtain ⟨v, -, hv⟩ := List.mem_map.1 hm
    unfold sh at hv; split at hv <;> omega
  · rw [← e0, vinc_map (sh_mono x)]; exact h.novinc

lemma good_iff {N x : ℕ} {t out D R : List ℕ} (h : St N t out D R) (hx : 0 < x) :
    G (ins x t) ↔ Cond out R x := by
  change ¬ C231 ((run (ins x t)).1 ++ (run (ins x t)).2) ↔ _
  rw [run_pos h hx]
  simp only [List.cons_append]
  rw [C231_insert]
  have e0 : (out.map (sh x) ++ (D.filter (x ≤ ·)).map (sh x)) ++
      (D.filter (· < x) ++ 0 :: R.map (sh x)) = (out ++ (D ++ 0 :: R)).map (sh x) := by
    conv_rhs => rw [desc_split x D h.D_desc]
    have e2 : (D.filter (· < x)).map (sh x) = D.filter (· < x) := by
      conv_rhs => rw [← List.map_id (D.filter (· < x))]
      apply List.map_congr_left
      intro v hv
      have : v < x := by simpa using (List.mem_filter.1 hv).2
      simp [sh, this]
    have e3 : sh x 0 = 0 := by simp [sh, hx]
    simp only [List.map_append, List.map_cons, e2, e3, List.append_assoc]
  have hno : ¬ C231 ((out.map (sh x) ++ (D.filter (x ≤ ·)).map (sh x)) ++
      (D.filter (· < x) ++ 0 :: R.map (sh x))) := by
    rw [e0, C231_map (sh_mono x)]; exact h.good'
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · intro o ho
      by_contra hc
      apply hn
      refine Or.inr (Or.inr (Or.inl ⟨sh x o, ?_, 0, by simp, ?_, ?_⟩))
      · exact List.mem_append_left _ (List.mem_map_of_mem ho)
      · have := h.out_pos o ho; unfold sh; split <;> omega
      · unfold sh; split <;> omega
    · intro c a hs ha hc
      apply hn
      refine Or.inr (Or.inr (Or.inr ⟨sh x c, sh x a, ?_, ?_, ?_⟩))
      · exact ((hs.map (sh x)).trans (List.sublist_cons_self _ _)).trans
          (List.sublist_append_right _ _)
      · unfold sh; split <;> omega
      · unfold sh; split <;> omega
  · rintro ⟨h1, h2⟩ (hc | ⟨a, b, hab, h3, h4⟩ | ⟨a, ha, c, -, -, h4⟩ | ⟨b, c, hbc, h3, h4⟩)
    · exact hno hc
    · exact hno ⟨a, b, 0, hab.append (List.singleton_sublist.2 (by simp)), by omega, h4⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
        have := h1 o ho
        unfold sh at h4; split at h4 <;> omega
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
        have : x ≤ o := by simpa using (List.mem_filter.1 ho).2
        unfold sh at h4; split at h4 <;> omega
    · have hD : ∀ v ∈ D.filter (· < x), v < x := fun v hv => by
        simpa using (List.mem_filter.1 hv).2
      rw [pair_append, pair_cons] at hbc
      rcases hbc with hbc | (hbc | ⟨rfl, -⟩) | ⟨hb, -⟩
      · have := hD b (hbc.subset (by simp)); omega
      · obtain ⟨l, hl, he⟩ := List.sublist_map_iff.1 hbc
        rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩ <;> simp at he
        obtain ⟨rfl, rfl⟩ := he
        refine h2 p q hl ?_ ?_
        · unfold sh at h3; split at h3 <;> omega
        · unfold sh at h4; split at h4 <;> omega
      · omega
      · have := hD b hb; omega

section Series
open PowerSeries

/-- sum over the pushes -/
def H {R : Type*} [AddCommMonoid R] (φ : List ℕ → R) : List ℕ → R
  | [] => 0
  | g :: rest => (∑ j ∈ Finset.range g, φ ((g - j) :: (j + 1) :: rest)) + H φ rest

def f : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, l => f k [1 + l.headD 0] + H (f k) l

noncomputable def cy (i : ℕ) (G : ℤ⟦X⟧⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun k => coeff i (coeff k G)

lemma cy_add (i) (G K) : cy i (G + K) = cy i G + cy i K := by ext k; simp [cy]
lemma cy_sub (i) (G K) : cy i (G - K) = cy i G - cy i K := by ext k; simp [cy]
lemma cy_mul (i) (G K) : cy i (G * K) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, cy p.1 G * cy p.2 K := by
  ext k
  simp only [cy, coeff_mk, coeff_mul, map_sum]
  rw [Finset.sum_comm]
lemma cy_X (i) (G) : cy i (X * G) = X * cy i G := by
  ext k
  rcases k with _ | k <;> simp [cy, coeff_succ_X_mul]
lemma cy_y_zero (G) : cy 0 (C X * G) = 0 := by
  ext k; simp [cy]
lemma cy_y_succ (i) (G) : cy (i+1) (C X * G) = cy i G := by
  ext k; simp [cy, coeff_succ_X_mul]
lemma cy_C (i) (s : ℤ⟦X⟧) : cy i (C s) = C (coeff i s) := by
  ext k; simp only [cy, coeff_mk, coeff_C]; split <;> simp
lemma cy_map_zero (s : ℤ⟦X⟧) : cy 0 (PowerSeries.map C s) = s := by
  ext k; simp [cy]
lemma cy_map_succ (i) (s : ℤ⟦X⟧) : cy (i+1) (PowerSeries.map C s) = 0 := by
  ext k; simp only [cy, coeff_mk, coeff_map, coeff_C]; simp

lemma exists_E {S : Type*} [CommRing S] (c : S) : ∃ E : S⟦X⟧, E = C c + X * E ^ 2 := by
  let K : S⟦X⟧ := PowerSeries.map (Nat.castRingHom S) catalanSeries
  have hK : K = 1 + X * K ^ 2 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom S)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at this
    change K ^ 2 * X + 1 = K at this
    linear_combination -this
  have h2 := congrArg (PowerSeries.rescale c) hK
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.rescale_X] at h2
  refine ⟨C c * PowerSeries.rescale c K, ?_⟩
  linear_combination (C c) * h2

lemma exists_G : ∃ (E G : ℤ⟦X⟧⟦X⟧) (S : ℤ⟦X⟧),
    S = PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries ∧
    E = C (PowerSeries.mk 1) + X * E ^ 2 ∧
    C X * G - X * G - X * (C X * (E * G)) = C X * C (PowerSeries.mk 1) - X * PowerSeries.map C S := by
  obtain ⟨E, hE⟩ := exists_E (PowerSeries.mk 1 : ℤ⟦X⟧)
  set S : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries with hS
  have hS1 : S = 1 + X * S + X * S ^ 2 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, ← hS] using this
  have hT := congrArg (PowerSeries.map (C : ℤ →+* ℤ⟦X⟧)) hS1
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at hT
  set T : ℤ⟦X⟧⟦X⟧ := PowerSeries.map C S
  have hc : (C X : ℤ⟦X⟧⟦X⟧) * C (PowerSeries.mk 1) = C (PowerSeries.mk 1) - 1 := by
    have : (X : ℤ⟦X⟧) * PowerSeries.mk 1 = PowerSeries.mk 1 - 1 := by
      have := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
      linear_combination -this
    rw [← map_mul, this, map_sub, map_one]
  set c : ℤ⟦X⟧⟦X⟧ := C (PowerSeries.mk 1)
  set y : ℤ⟦X⟧⟦X⟧ := C X
  have hD : IsUnit (1 - X - X * T - X * E : ℤ⟦X⟧⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨Q, hQ⟩ := hD.exists_right_inv
  refine ⟨E, E * (1 + X * Q), S, rfl, hE, ?_⟩
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ⟦X⟧))
  apply hD.mul_left_cancel
  -- G * D = E * (1 - F - θ)
  have h1 : (1 - X - X * T - X * E) * (E * (1 + X * Q)) = E * (1 - X * T - X * E) := by
    linear_combination E * X * hQ
  have h2 : (y - X - X * y * E) * E = c - 1 - X * E := by
    linear_combination y * hE + hc
  have h3 : X * c = X * E - (X * E) ^ 2 := by linear_combination -X * hE
  calc _ = X * ((y - X - X * y * E) * ((1 - X - X * T - X * E) * (E * (1 + X * Q)))) := by ring
    _ = X * (c - 1 - X * E) * (1 - X * T - X * E) := by rw [h1]; linear_combination X * (1 - X * T - X * E) * h2
    _ = _ := by
      rw [hc]
      linear_combination (X:ℤ⟦X⟧⟦X⟧) * h3 + (X:ℤ⟦X⟧⟦X⟧) * X * hT 

lemma exists_U : ∃ (e U : ℕ → ℤ⟦X⟧), e 0 = 1 ∧
    U 1 = PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries ∧
    U 0 = 1 + X * U 1 ∧
    (∀ i, e (i+1) = 1 + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * e (p.2+1)) ∧
    (∀ i, U (i+1) - 1 - X * U (i+2) = X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, U (p.1+1)
      + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * (U (p.2+1) - 1 - X * U (p.2+2))) := by
  obtain ⟨E, G, S, hS, hE, hG⟩ := exists_G
  have h0 : cy 0 G = S := by
    have := congrArg (cy 0) hG
    simp only [cy_sub, cy_X, cy_y_zero, cy_map_zero] at this
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ))
    linear_combination -this
  have hs : ∀ i, cy i G - 1 - X * cy (i+1) G = X * cy i (E * G) := by
    intro i
    have := congrArg (cy (i+1)) hG
    simp only [cy_sub, cy_X, cy_y_succ, cy_map_succ, cy_C] at this
    simp at this
    linear_combination this
  have he : ∀ i, cy i E = 1 + X * cy i (E * E) := by
    intro i
    have := congrArg (cy i) hE
    rw [cy_add, cy_X, cy_C, pow_two] at this
    simpa using this
  have h4 : E * G = G * C (PowerSeries.mk 1) + E * (X * (E * G)) := by
    linear_combination G * hE
  refine ⟨fun n => if n = 0 then 1 else cy (n-1) E,
    fun n => if n = 0 then 1 + X * S else cy (n-1) G, rfl, ?_, ?_, ?_, ?_⟩
  · simp [h0, hS]
  · simp [h0]
  · intro i
    simpa [cy_mul] using he i
  · intro i
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, OfNat.ofNat_ne_zero, ite_false,
      Nat.add_sub_cancel, show ∀ n, n + 2 - 1 = n + 1 from fun n => rfl]
    rw [hs, h4, cy_add, cy_mul, cy_mul, mul_add]
    congr 2
    · apply Finset.sum_congr rfl; intro p _; rw [cy_C]; simp
    · apply Finset.sum_congr rfl; intro p _; rw [cy_X, hs]

lemma f_eq : ∀ k, f k [1] = Nat.largeSchroder k := by
  obtain ⟨e, U, he0, hU1, hU0, he, hU⟩ := exists_U
  let A : ℕ → ℤ⟦X⟧ := fun t => U t - 1 - X * U (t+1)
  let W : List ℕ → ℤ⟦X⟧ := fun l => l.foldr (fun t w => A t + e t * w) 0
  let V : List ℕ → ℤ⟦X⟧ := fun l => 1 + X * U (1 + l.headD 0) + W l
  have hA0 : A 0 = 0 := by simp only [A, hU0]; ring
  have hWc : ∀ t l, W (t :: l) = A t + e t * W l := fun _ _ => rfl
  have hVc : ∀ t l, V (t :: l) = U t + e t * W l := by
    intro t l
    simp only [V, hWc, A, List.headD_cons, add_comm 1 t]; ring
  have key : ∀ l, W l = X * H V l := by
    intro l
    induction l with
    | nil => simp [W, H]
    | cons t rest ih =>
      rcases t with _ | i
      · simp [H, hWc, hA0, he0, ih]
      · have hs : ∑ j ∈ Finset.range (i+1), V ((i + 1 - j) :: (j + 1) :: rest)
            = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
              (U (p.1+1) + e (p.1+1) * (A (p.2+1) + e (p.2+1) * W rest)) := by
          rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply Finset.sum_congr rfl
          intro j hj
          have : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
          simp only [Prod.swap, hVc, hWc]
          rw [show i + 1 - j = i - j + 1 by omega]
        rw [H, hs, hWc, mul_add, ← ih]
        have h1 := hU i
        have h2 := he i
        change A (i+1) = X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, U (p.1+1)
          + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * A (p.2+1) at h1
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        rw [← Finset.sum_mul, h1]
        linear_combination (W rest) * h2
  have hV : ∀ l, V l = 1 + X * V [1 + l.headD 0] + X * H V l := by
    intro l
    rw [← key, hVc]; simp [V, W]
  have hH : ∀ k l, coeff k (H V l) = H (fun l => coeff k (V l)) l := by
    intro k l
    induction l with
    | nil => simp [H]
    | cons t rest ih => simp [H, ih]
  have hH2 : ∀ k l, ((H (f k) l : ℕ) : ℤ) = H (fun l => (f k l : ℤ)) l := by
    intro k l
    induction l with
    | nil => simp [H]
    | cons t rest ih => simp [H, ih]
  have main : ∀ k l, (f k l : ℤ) = coeff k (V l) := by
    intro k
    induction k with
    | zero => intro l; rw [hV]; simp [f]
    | succ k ih =>
      intro l
      rw [hV, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, hH, f]
      push_cast
      rw [hH2, ih]
      simp [coeff_one, ih]
  intro k
  have := main k [1]
  rw [hVc] at this
  simp only [W, List.foldr_nil, mul_zero, add_zero, hU1, coeff_map, coeff_largeSchroderSeries] at this
  simp only [Nat.coe_castRingHom, Nat.cast_inj] at this
  exact this
end Series

/-! ### Labels and the generating tree -/

open Classical in
/-- the set of insertable positive values -/
noncomputable def act (N : ℕ) (out R : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (Cond out R)

/-- the label of a state -/
def L : Finset ℕ → List ℕ → List ℕ
  | A, [] => [A.card]
  | A, d :: D => (A.filter (d < ·)).card :: L (A.filter (· ≤ d)) D

/-- the label after the insertion of `x` -/
def nl (A : Finset ℕ) (D : List ℕ) (x : ℕ) : List ℕ :=
  (A.filter fun z => x ≤ z ∧ ∀ d ∈ D, x ≤ d → z ≤ d).card ::
    L (A.filter (· ≤ x)) (D.filter (· < x))

lemma sum_rank {R : Type*} [AddCommMonoid R] : ∀ (B : Finset ℕ) (ψ : ℕ → ℕ → R),
    ∑ x ∈ B, ψ (B.filter (x ≤ ·)).card (B.filter (· ≤ x)).card =
      ∑ j ∈ Finset.range B.card, ψ (B.card - j) (j + 1) := by
  intro B
  induction B using Finset.induction_on_max with
  | empty => intro ψ; simp
  | insert M B hM ih =>
    intro ψ
    have hMB : M ∉ B := fun h => lt_irrefl _ (hM M h)
    rw [Finset.sum_insert hMB, Finset.card_insert_of_notMem hMB, Finset.sum_range_succ]
    have e1 : (insert M B).filter (M ≤ ·) = {M} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · rfl
        · have := hM z h; omega
      · rintro rfl; simp
    have e2 : (insert M B).filter (· ≤ M) = insert M B := by
      rw [Finset.filter_eq_self]; intro z hz
      rcases Finset.mem_insert.1 hz with rfl | h
      · exact le_rfl
      · exact (hM z h).le
    rw [e1, e2, Finset.card_insert_of_notMem hMB, Finset.card_singleton, add_comm]
    have e3 : B.card + 1 - B.card = 1 := by omega
    rw [e3]
    congr 1
    have := ih (fun a b => ψ (a + 1) b)
    have e4 : ∑ j ∈ Finset.range B.card, ψ (B.card + 1 - j) (j + 1) =
        ∑ j ∈ Finset.range B.card, ψ (B.card - j + 1) (j + 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.1 hj
      rw [show B.card + 1 - j = B.card - j + 1 by omega]
    rw [e4, ← this]
    apply Finset.sum_congr rfl
    intro x hx
    have hxM := hM x hx
    have e5 : (insert M B).filter (x ≤ ·) = insert M (B.filter (x ≤ ·)) := by
      rw [Finset.filter_insert, ite_eq_left hxM.le]
    have e6 : (insert M B).filter (· ≤ x) = B.filter (· ≤ x) := by
      rw [Finset.filter_insert, ite_eq_right (by omega)]
    rw [e5, e6, Finset.card_insert_of_notMem (by simp [hMB])]

lemma sum_nl {R : Type*} [AddCommMonoid R] (φ : List ℕ → R) : ∀ (D : List ℕ) (A : Finset ℕ),
    D.Pairwise (· > ·) → ∑ x ∈ A, φ (nl A D x) = H φ (L A D) := by
  intro D
  induction D with
  | nil =>
    intro A _
    have := sum_rank A (fun a b => φ [a, b])
    simpa [nl, L, H] using this
  | cons d D ih =>
    intro A hD
    rw [List.pairwise_cons] at hD
    rw [← Finset.sum_filter_add_sum_filter_not A (d < ·), L, H]
    congr 1
    · rw [← sum_rank (A.filter (d < ·)) (fun a b => φ (a :: b :: L (A.filter (· ≤ d)) D))]
      apply Finset.sum_congr rfl
      intro x hx
      have hdx : d < x := (Finset.mem_filter.1 hx).2
      congr 1
      unfold nl
      have e1 : (d :: D).filter (· < x) = d :: D := by
        rw [List.filter_eq_self]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simpa using hdx
        · have := hD.1 z hz; simp; omega
      rw [e1, L]
      congr 2
      · ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩
          refine ⟨h1, h2, ?_⟩
          intro e he hxe
          rcases List.mem_cons.1 he with rfl | he
          · omega
          · have := hD.1 e he; omega
      · congr 1
        ext z; simp only [Finset.mem_filter]; tauto
      · congr 1
        ext z; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · have e0 : A.filter (fun x => ¬ d < x) = A.filter (· ≤ d) := by
        ext z; simp
      rw [e0, ← ih _ hD.2]
      apply Finset.sum_congr rfl
      intro x hx
      have hdx : x ≤ d := (Finset.mem_filter.1 hx).2
      congr 1
      unfold nl
      have e1 : (d :: D).filter (· < x) = D.filter (· < x) := by
        rw [List.filter_cons_of_neg]; simpa using hdx
      rw [e1]
      congr 2
      · ext z
        simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
        tauto
      · ext z; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩

lemma L_head (A : Finset ℕ) (D : List ℕ) (hD : D.Pairwise (· > ·)) :
    (L A D).headD 0 = (A.filter fun z => ∀ d ∈ D, d < z).card := by
  rcases D with _ | ⟨d, D⟩
  · simp [L]
  · rw [List.pairwise_cons] at hD
    simp only [L, List.headD_cons]
    congr 1
    ext z
    simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, fun e he => by have := hD.1 e he; omega⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩

lemma mem_act {N : ℕ} {out R : List ℕ} {x : ℕ} :
    x ∈ act N out R ↔ (1 ≤ x ∧ x ≤ N) ∧ Cond out R x := by
  simp [act]

lemma sublist_pair_map {g : ℕ → ℕ} {c a : ℕ} {R : List ℕ} (h : List.Sublist [c, a] (R.map g)) :
    ∃ c' a', List.Sublist [c', a'] R ∧ c = g c' ∧ a = g a' := by
  obtain ⟨l, hl, he⟩ := List.sublist_map_iff.1 h
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, l⟩⟩⟩ <;> simp at he
  exact ⟨p, q, hl, he.1, he.2⟩

lemma label_pos {N x : ℕ} {t out D R : List ℕ} (_h : St N t out D R) (hx : x ∈ act N out R) :
    L (act (N + 1) (out.map (sh x) ++ (D.filter (x ≤ ·)).map (sh x)) (R.map (sh x)))
      (x :: D.filter (· < x)) = nl (act N out R) D x := by
  obtain ⟨⟨hx1, hxN⟩, hc1, hc2⟩ := mem_act.1 hx
  have key : ∀ y, y ∈ act (N + 1) (out.map (sh x) ++ (D.filter (x ≤ ·)).map (sh x)) (R.map (sh x)) ↔
      (y ≤ x ∧ y ∈ act N out R) ∨
      (x < y ∧ y - 1 ∈ act N out R ∧ ∀ d ∈ D, x ≤ d → y - 1 ≤ d) := by
    intro y
    simp only [mem_act]
    rcases le_or_gt y x with hy | hy
    · constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine Or.inl ⟨hy, ⟨h1, by omega⟩, fun o ho => hy.trans (hc1 o ho), ?_⟩
        intro c a hs ha hc
        refine h4 _ _ (hs.map (sh x)) ?_ ?_
        · unfold sh; split <;> omega
        · unfold sh; split <;> omega
      · rintro (⟨-, ⟨h1, h2⟩, h3, h4⟩ | ⟨h1, -⟩)
        · refine ⟨⟨h1, by omega⟩, ?_, ?_⟩
          · intro o ho
            rcases List.mem_append.1 ho with ho | ho
            · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
              have := hc1 o' ho'
              unfold sh; split <;> omega
            · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
              have : x ≤ o' := by simpa using (List.mem_filter.1 ho').2
              unfold sh; split <;> omega
          · intro c a hs ha hc
            obtain ⟨c', a', hs', rfl, rfl⟩ := sublist_pair_map hs
            refine h4 _ _ hs' ?_ ?_
            · unfold sh at ha; split at ha <;> omega
            · unfold sh at hc; split at hc <;> omega
        · omega
    · constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        refine Or.inr ⟨hy, ⟨⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩
        · intro o ho
          have := h3 _ (List.mem_append_left _ (List.mem_map_of_mem ho))
          unfold sh at this; split at this <;> omega
        · intro c a hs ha hc
          refine h4 _ _ (hs.map (sh x)) ?_ ?_
          · unfold sh; split <;> omega
          · unfold sh; split <;> omega
        · intro d hd hxd
          have := h3 (sh x d) (List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_filter.2 ⟨hd, by simpa using hxd⟩)))
          unfold sh at this; split at this <;> omega
      · rintro (⟨h1, -⟩ | ⟨-, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩)
        · omega
        · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
          · intro o ho
            rcases List.mem_append.1 ho with ho | ho
            · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
              have := hc1 o' ho'
              have := h3 o' ho'
              unfold sh; split <;> omega
            · obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
              have hh : x ≤ o' := by simpa using (List.mem_filter.1 ho').2
              have := h5 o' (List.mem_filter.1 ho').1 hh
              unfold sh; split <;> omega
          · intro c a hs ha hc
            obtain ⟨c', a', hs', rfl, rfl⟩ := sublist_pair_map hs
            have hcx : x ≤ c' := by unfold sh at hc; split at hc <;> omega
            have hax : ¬ a' < x := fun hh => hc2 _ _ hs' hh hcx
            refine h4 _ _ hs' ?_ ?_
            · unfold sh at ha; split at ha <;> omega
            · unfold sh at hc; split at hc <;> omega
  rw [L, nl]
  congr 1
  · symm
    apply Finset.card_bij (fun z _ => z + 1)
    · intro z hz
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hz
      refine Finset.mem_filter.2 ⟨(key _).2 (Or.inr ⟨by omega, by simpa using h1, ?_⟩), by omega⟩
      simpa using h3
    · intro a _ b _ hab; omega
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      rcases (key _).1 h1 with h3 | ⟨-, h3, h4⟩
      · omega
      · exact ⟨y - 1, Finset.mem_filter.2 ⟨h3, by omega, h4⟩, by omega⟩
  · congr 1
    ext y
    simp only [Finset.mem_filter, key]
    constructor
    · rintro ⟨⟨-, h1⟩ | ⟨h1, -⟩, h2⟩
      · exact ⟨h1, h2⟩
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h2, h1⟩, h2⟩

lemma label_zero {N : ℕ} {t out D R : List ℕ} (h : St N t out D R) :
    L (act (N + 1) (out.map (sh 0)) ((D ++ 0 :: R).map (sh 0))) [] =
      [1 + (L (act N out R) D).headD 0] := by
  rw [L_head _ _ h.D_desc, L]
  have key : act (N + 1) (out.map (sh 0)) ((D ++ 0 :: R).map (sh 0)) =
      insert 1 (((act N out R).filter fun z => ∀ d ∈ D, d < z).image (· + 1)) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, mem_act]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      by_cases hy : y = 1
      · exact Or.inl hy
      · refine Or.inr ⟨y - 1, ⟨⟨⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩, by omega⟩
        · intro o ho
          have := h3 _ (List.mem_map_of_mem ho)
          simp [sh] at this; omega
        · intro c a hs ha hc
          refine h4 (sh 0 c) (sh 0 a) (List.Sublist.map (sh 0) (l₁ := [c, a])
            ((hs.trans (List.sublist_cons_self _ _)).trans (List.sublist_append_right _ _))) ?_ ?_
          · simp [sh]; omega
          · simp [sh]; omega
        · intro d hd
          by_contra hc
          refine h4 (sh 0 d) (sh 0 0) (List.Sublist.map (sh 0) (l₁ := [d, 0])
            (pair_append.2 (Or.inr (Or.inr ⟨hd, by simp⟩)))) ?_ ?_
          · simp [sh]; omega
          · simp [sh]; omega
    · rintro (rfl | ⟨z, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩)
      · refine ⟨⟨le_rfl, by omega⟩, ?_, ?_⟩
        · intro o ho; obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho; simp [sh]
        · intro c a hs ha
          obtain ⟨c', a', -, rfl, rfl⟩ := sublist_pair_map hs
          simp [sh] at ha
      · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · intro o ho; obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
          have := h3 o' ho'; simp [sh]; omega
        · intro c a hs ha hc
          obtain ⟨c', a', hs', rfl, rfl⟩ := sublist_pair_map hs
          simp [sh] at ha hc
          rw [pair_append, pair_cons] at hs'
          rcases hs' with hs' | (hs' | ⟨rfl, -⟩) | ⟨hs', -⟩
          · have := h5 c' (hs'.subset (by simp)); omega
          · exact h4 _ _ hs' (by omega) (by omega)
          · omega
          · have := h5 c' hs'; omega
  rw [key, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective 1),
    add_comm]
  intro hm
  obtain ⟨z, hz, hz1⟩ := Finset.mem_image.1 hm
  have := (mem_act.1 (Finset.mem_filter.1 hz).1).1.1
  omega

open Classical in
/-- number of good descendants after `k` further insertions -/
noncomputable def desc : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, N, t => ∑ x ∈ Finset.range (N + 1), if G (ins x t) then desc k (N + 1) (ins x t) else 0

lemma desc_eq : ∀ (k N : ℕ) (t out D R : List ℕ), St N t out D R →
    desc k N t = f k (L (act N out R) D) := by
  classical
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro N t out D R h
    have h0 := st_zero h
    rw [desc, f, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
      ite_eq_left h0.good, ih _ _ _ _ _ h0, label_zero h]
    congr 1
    have e : ∑ x ∈ Finset.Ico (0 + 1) (N + 1),
        (if G (ins x t) then desc k (N + 1) (ins x t) else 0) =
        ∑ x ∈ act N out R, desc k (N + 1) (ins x t) := by
      rw [act, Finset.sum_filter]
      have : Finset.Ico (0 + 1) (N + 1) = Finset.Icc 1 N := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [this]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : 0 < x := by have := (Finset.mem_Icc.1 hx).1; omega
      by_cases hg : G (ins x t)
      · rw [ite_eq_left hg, ite_eq_left ((good_iff h hx').1 hg)]
      · rw [ite_eq_right hg, ite_eq_right (fun h' => hg ((good_iff h hx').2 h'))]
    rw [e, ← sum_nl (f k) D _ h.D_desc]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨⟨hx1, hxN⟩, hc⟩ := mem_act.1 hx
    have h1 : St (N + 1) (ins x t) _ _ _ :=
      ⟨run_pos h hx1, ins_perm h.perm hxN, (good_iff h hx1).2 hc⟩
    rw [ih _ _ _ _ _ h1, label_pos h hx]

open Classical in
/-- the good words on the letters `0, ..., N-1` -/
noncomputable def good (N : ℕ) : Finset (List ℕ) :=
  ((List.range N).permutations.toFinset).filter G

lemma mem_good {N : ℕ} {t : List ℕ} : t ∈ good N ↔ t.Perm (List.range N) ∧ G t := by
  simp [good, List.mem_permutations]

lemma sum_good (k N : ℕ) :
    ∑ t ∈ good N, desc (k + 1) N t = ∑ u ∈ good (N + 1), desc k (N + 1) u := by
  classical
  simp only [desc]
  rw [← Finset.sum_product', ← Finset.sum_filter]
  apply Finset.sum_bij (fun p _ => ins p.2 p.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_good] at hp ⊢
    exact ⟨ins_perm hp.1.1.1 (by omega), hp.2⟩
  · rintro ⟨t, x⟩ _ ⟨t', x'⟩ _ h
    simp only [ins] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp at h2; subst h2
    rw [List.map_injective_iff.2 (sh_mono x).injective h1]
  · intro u hu
    rw [mem_good] at hu
    obtain ⟨hu, hg⟩ := hu
    have hne : u ≠ [] := by
      rintro rfl; have := hu.length_eq; simp at this
    obtain ⟨u', x, rfl⟩ := List.eq_nil_or_concat'  u |>.resolve_left hne
    have hnd : (u' ++ [x]).Nodup := hu.nodup_iff.2 List.nodup_range
    rw [List.nodup_append] at hnd
    have hxu : ∀ v ∈ u', v ≠ x := fun v hv => hnd.2.2 v hv x (by simp)
    have hmem : ∀ v, v ∈ u' ∨ v = x ↔ v < N + 1 := by
      intro v; have := hu.mem_iff (a := v); simpa using this
    let un : ℕ → ℕ := fun v => if v < x then v else v - 1
    have hun : ∀ v, v ≠ x → sh x (un v) = v := by
      intro v hv; simp only [un, sh]; split_ifs <;> omega
    have he : ins x (u'.map un) = u' ++ [x] := by
      simp only [ins, List.map_map]
      congr 1
      conv_rhs => rw [← List.map_id u']
      apply List.map_congr_left
      intro v hv; exact hun v (hxu v hv)
    have hxN : x < N + 1 := (hmem x).1 (Or.inr rfl)
    refine ⟨(u'.map un, x), ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_good]
    rw [he]
    refine ⟨⟨⟨?_, G_of_ins (he ▸ hg)⟩, hxN⟩, hg⟩
    have hnd2 : (u'.map un).Nodup := by
      apply List.Nodup.of_map (sh x)
      have := List.append_inj' he rfl
      rw [this.1]; exact hnd.1
    rw [List.perm_ext_iff_of_nodup hnd2 List.nodup_range]
    intro v
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := (hmem w).1 (Or.inl hw)
      have h2 := hxu w hw
      simp only [un]; split <;> omega
    · intro hv
      have h1 : sh x v < N + 1 := by unfold sh; split <;> omega
      have h2 : sh x v ≠ x := by unfold sh; split <;> omega
      refine ⟨sh x v, ((hmem _).2 h1).resolve_right h2, ?_⟩
      simp only [un, sh]; split_ifs <;> omega
  · intro p _; rfl

lemma st_one : St 1 [0] [] [] [] := by
  have hr : run [0] = ([], [] ++ 0 :: []) := by simp [run, step, pops]
  refine ⟨hr, by simp, ?_⟩
  change ¬ C231 ((run [0]).1 ++ (run [0]).2)
  rw [hr]
  rintro ⟨a, b, c, h, -⟩
  simpa using h.length_le

lemma card_good (k : ℕ) : (good (k + 1)).card = f k [1] := by
  have h : ∀ j N, ∑ t ∈ good N, desc j N t = (good (N + j)).card := by
    intro j
    induction j with
    | zero => intro N; simp [desc]
    | succ j ih => intro N; rw [sum_good, ih]; congr 2; omega
  have h1 : good 1 = {[0]} := by
    ext t
    rw [mem_good, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; simpa using h
    · rintro rfl; exact ⟨st_one.perm, st_one.good⟩
  have h2 := h k 1
  rw [h1, Finset.sum_singleton, desc_eq k 1 _ _ _ _ st_one, add_comm] at h2
  rw [← h2]
  have : act 1 [] [] = {1} := by
    ext x; rw [mem_act]; simp [Cond]; omega
  simp [L, this]

lemma mem_sortClass {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ SortClass n ↔ (List.ofFn fun i => (π i : ℕ)) ∈ good n := by
  have hw : word π = (List.ofFn fun i => (π i : ℕ)).map (· + 1) := by
    simp [word, List.map_ofFn, Function.comp_def]
  have hp : (List.ofFn fun i => (π i : ℕ)).Perm (List.range n) := by
    have hnd : (List.ofFn fun i => (π i : ℕ)).Nodup := by
      rw [List.nodup_ofFn]; intro a b h; exact π.injective (Fin.ext h)
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro v
    simp only [List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact (π i).2
    · intro hv; exact ⟨π.symm ⟨v, hv⟩, by simp⟩
  have hsm : StrictMono (fun v : ℕ => v + 1) := fun a b h => Nat.succ_lt_succ h
  have hp1 : (word π).Perm (List.range' 1 n) := by
    rw [hw]
    have := hp.map (· + 1)
    rw [List.range'_eq_map_range]
    simpa only [add_comm 1] using this
  rw [mem_good, SortClass, Set.mem_ofPred_eq, knuth ((stackSort_perm _).trans hp1), hw,
    stackSort_map hsm, C231_map hsm]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

lemma card_sortClass (n : ℕ) : Nat.card (SortClass n) = (good n).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun π => ⟨List.ofFn fun i => (π.1 i : ℕ), (mem_sortClass π.1).1 π.2⟩) ⟨?_, ?_⟩
  · rintro ⟨π, hπ⟩ ⟨ρ, hρ⟩ h
    simp only [Subtype.mk.injEq] at h
    have := List.ofFn_injective h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Fin.ext (congrFun this i)
  · rintro ⟨t, ht⟩
    obtain ⟨hp, hg⟩ := mem_good.1 ht
    have hlen : t.length = n := by simpa using hp.length_eq
    subst hlen
    have hnd : t.Nodup := hp.nodup_iff.2 List.nodup_range
    let g : Fin t.length → Fin t.length := fun i =>
      ⟨t.get i, by simpa using hp.subset (List.get_mem t i)⟩
    have hgi : Function.Injective g := by
      intro a b h
      exact (List.nodup_iff_injective_get.1 hnd) (by simpa [g] using congrArg Fin.val h)
    let π : Equiv.Perm (Fin t.length) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hgi)
    have he : (List.ofFn fun i => (π i : ℕ)) = t := by
      change (List.ofFn fun i => t.get i) = t
      exact List.ofFn_get t
    refine ⟨⟨π, (mem_sortClass π).2 (by rw [he]; exact ht)⟩, ?_⟩
    apply Subtype.ext
    exact he

theorem solution : Statement := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [card_sortClass, card_good, f_eq, Nat.add_sub_cancel]

end Swarm
