
/-! ### Arrows: definability from the 1-neighborhood -/

section arrows
variable {V : RelFamily} {α : Type}

lemma df_nb (hN : nbhdRel ∈ V 2) (i j : α) : Df V {z : α → ℤ | |z i - z j| = 1} := by
  exact df_pre (df_atom hN) ![i, j]

lemma abs_one {a : ℤ} : |a| = 1 ↔ a = 1 ∨ a = -1 := by
  rw [abs_eq (by norm_num)]

/-- The point at (signed) distance `d` from `x` in the direction of its neighbor `y`. -/
lemma df_G (hN : nbhdRel ∈ V 2) (d : ℕ) : ∀ {α : Type} [Finite α] (i j k : α),
    Df V {z : α → ℤ | |z j - z i| = 1 ∧ z k = z i + (z j - z i) * d} := by
  induction d with
  | zero =>
    intro α _ i j k
    convert df_and (df_nb hN j i) (df_eq (V := V) k i) using 2
    ext z; simp
  | succ d ih =>
    intro α _ i j k
    have := df_ex1 (V := V) (P := fun (z : α → ℤ) w => |z j - z i| = 1 ∧ (¬ w = z i ∧
      (|w - z j| = 1 ∧ z k = z j + (w - z j) * d)))
      (df_and (df_nb hN (Sum.inl j) (Sum.inl i))
        (df_and (df_not (df_eq (Sum.inr ()) (Sum.inl i)))
          (ih (α := α ⊕ Unit) (Sum.inl j) (Sum.inr ()) (Sum.inl k))))
    convert this using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z j + (z j - z i), h1, ?_, ?_, ?_⟩
      · rw [abs_one] at h1; omega
      · rw [← h1]; congr 1; ring
      · rw [h2]; push_cast; ring
    · rintro ⟨w, h1, h2, h3, h4⟩
      refine ⟨h1, ?_⟩
      have : w = z j + (z j - z i) := by
        rw [abs_one] at h1 h3; omega
      subst this
      rw [h4]; push_cast; ring

lemma df_Gz (hN : nbhdRel ∈ V 2) (d : ℤ) {α : Type} [Finite α] (i j k : α) :
    Df V {z : α → ℤ | |z j - z i| = 1 ∧ z k = z i + (z j - z i) * d} := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact df_G hN n i j k
  · have := df_ex1 (V := V) (P := fun (z : α → ℤ) w => |z j - z i| = 1 ∧ (¬ w = z j ∧
      (|w - z i| = 1 ∧ z k = z i + (w - z i) * n)))
      (df_and (df_nb hN (Sum.inl j) (Sum.inl i))
        (df_and (df_not (df_eq (Sum.inr ()) (Sum.inl j)))
          (df_G hN n (α := α ⊕ Unit) (Sum.inl i) (Sum.inr ()) (Sum.inl k))))
    convert this using 1
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z i - (z j - z i), h1, ?_, ?_, ?_⟩
      · rw [abs_one] at h1; omega
      · rw [← h1, abs_sub_comm (z j)]; congr 1; ring
      · rw [h2]; ring
    · rintro ⟨w, h1, h2, h3, h4⟩
      refine ⟨h1, ?_⟩
      have : w = z i - (z j - z i) := by
        rw [abs_one] at h1 h3; omega
      subst this
      rw [h4]; ring

lemma df_dist (hN : nbhdRel ∈ V 2) (d : ℕ) {α : Type} [Finite α] (i j : α) :
    Df V {z : α → ℤ | |z i - z j| = d} := by
  have := df_ex1 (V := V) (P := fun (z : α → ℤ) w => |w - z i| = 1 ∧ z j = z i + (w - z i) * d)
    (df_G hN d (α := α ⊕ Unit) (Sum.inl i) (Sum.inr ()) (Sum.inl j))
  convert this using 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases (abs_eq (by positivity)).1 h with h | h
    · exact ⟨z i - 1, by simp, by linarith⟩
    · exact ⟨z i + 1, by simp, by linarith⟩
  · rintro ⟨w, h1, h2⟩
    rw [h2, show z i - (z i + (w - z i) * d) = -((w - z i) * d) by ring, abs_neg, abs_mul, h1]
    simp

/-- Points placed relative to arrows `(x i, y i)` satisfy a relation from `V`: definable. -/
lemma df_place (hN : nbhdRel ∈ V 2) {n k : ℕ} {S : Set (Fin k → ℤ)} (hS : S ∈ V k)
    (t : Fin k → Fin n × ℤ) :
    Df V {z : Fin n ⊕ Fin n → ℤ | (∀ i, |z (Sum.inr i) - z (Sum.inl i)| = 1) ∧
      (fun j => z (Sum.inl (t j).1) +
        (z (Sum.inr (t j).1) - z (Sum.inl (t j).1)) * (t j).2) ∈ S} := by
  have := df_ex (V := V) (β := Fin k) (P := fun (z : Fin n ⊕ Fin n → ℤ) w =>
      (∀ i, |z (Sum.inr i) - z (Sum.inl i)| = 1) ∧
      ((∀ j, |z (Sum.inr (t j).1) - z (Sum.inl (t j).1)| = 1 ∧ w j = z (Sum.inl (t j).1) +
        (z (Sum.inr (t j).1) - z (Sum.inl (t j).1)) * (t j).2) ∧ (fun j => w j) ∈ S))
    (df_and (df_all fun i => df_nb hN (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl i)))
      (df_and (df_all fun j => df_Gz hN (t j).2 (Sum.inl (Sum.inl (t j).1))
        (Sum.inl (Sum.inr (t j).1)) (Sum.inr j))
        (df_pre (df_atom hS) (fun j => Sum.inr j))))
  convert this using 1
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, fun j => ⟨h1 _, rfl⟩, h2⟩
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    convert h3 using 1
    funext j
    exact (h2 j).2.symm
end arrows

/-- A relation that is a union of classes of a finite definable partition is definable. -/
lemma df_partition {V : RelFamily} {α κ : Type} [Finite κ] (Q : κ → Set (α → ℤ))
    (hQ : ∀ i, Df V (Q i)) (R : Set (α → ℤ))
    (h : ∀ x y, (∀ i, x ∈ Q i ↔ y ∈ Q i) → x ∈ R → y ∈ R) : Df V R := by
  have := Set.definable_iUnion_of_finite (A := (∅ : Set ℤ)) (L := famLang V)
    (ι := {P : κ → Prop // ∃ x ∈ R, ∀ i, x ∈ Q i ↔ P i})
    (f := fun P => {y | ∀ i, y ∈ Q i ↔ P.1 i})
    (fun P => df_all fun i => df_iff (hQ i) (df_const _))
  convert this using 1
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hy
    exact ⟨⟨fun i => y ∈ Q i, y, hy, fun i => Iff.rfl⟩, fun i => Iff.rfl⟩
  · rintro ⟨⟨P, x, hx, hP⟩, hy⟩
    exact h x y (fun i => (hP i).trans (hy i).symm) hx

/-! ### Signed words -/

/-- Words: lists of letters with signs. -/
abbrev W := List (ℕ × Bool)

/-- sign of a letter -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- Letters of a word. -/
abbrev ks (u : W) : List ℕ := u.map Prod.fst

/-- No repeated letters. -/
abbrev Nd (u : W) : Prop := (ks u).Nodup

/-- Reverse a word and flip all signs. -/
def rv (u : W) : W := (u.map (fun a => (a.1, !a.2))).reverse

/-- The arrows at positions `p` with directions `s` spell the word `u`, with gaps `> D`. -/
def Spell (D : ℤ) (p : ℕ → ℤ) (s : ℕ → Bool) (u : W) : Prop :=
  u.Pairwise (fun a b => p a.1 + D < p b.1) ∧ ∀ a ∈ u, s a.1 = a.2

/-- Points placed relative to arrows. -/
def pt (p : ℕ → ℤ) (s : ℕ → Bool) {k : ℕ} (t : Fin k → ℕ × ℤ) : Fin k → ℤ :=
  fun j => p (t j).1 + sg (s (t j).1) * (t j).2

/-- `R` does not distinguish the words `u` and `v`, for points placed relative to arrows that are
far apart and spell `u`, respectively `v`. -/
def Inv {k : ℕ} (R : Set (Fin k → ℤ)) (u v : W) : Prop :=
  ∀ t : Fin k → ℕ × ℤ, (∀ j, (t j).1 ∈ ks u) → ∃ D : ℤ, ∀ p s p' s',
    Spell D p s u → Spell D p' s' v → (pt p s t ∈ R ↔ pt p' s' t ∈ R)

/-- Indistinguishability of words by the space `V`. -/
def E (V : RelFamily) (u v : W) : Prop :=
  Nd u ∧ (ks u).Perm (ks v) ∧ ∀ k, ∀ R ∈ V k, Inv R u v

lemma Spell.mono {D D' : ℤ} (h : D ≤ D') {p s u} (H : Spell D' p s u) : Spell D p s u :=
  ⟨H.1.imp fun h' => by omega, H.2⟩

lemma ks_rv (u : W) : ks (rv u) = (ks u).reverse := by
  simp [rv, ks, List.map_reverse, Function.comp_def]

lemma rv_rv (u : W) : rv (rv u) = u := by
  simp [rv, List.map_reverse, Function.comp_def]

lemma rv_append (u v : W) : rv (u ++ v) = rv v ++ rv u := by simp [rv]

lemma mem_ks {u : W} {i : ℕ} : i ∈ ks u ↔ ∃ e, (i, e) ∈ u := by simp [ks]

lemma Nd.sign {u : W} (h : Nd u) {i e e'} (h1 : (i, e) ∈ u) (h2 : (i, e') ∈ u) : e = e' := by
  have := List.inj_on_of_nodup_map h h1 h2 rfl
  simpa using this

lemma exSpell (D : ℤ) {u : W} (h : Nd u) : ∃ p s, Spell D p s u := by
  classical
  refine ⟨fun i => ((ks u).idxOf i : ℤ) * (|D| + 1),
    fun i => decide ((i, true) ∈ u), ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have e : ∀ i (hi : i < u.length), (ks u).idxOf u[i].1 = i := by
      intro i hi
      have := List.Nodup.idxOf_getElem h i (by simpa using hi)
      simpa using this
    simp only [e]
    have h1 : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
    have h2 : 0 ≤ |D| := abs_nonneg D
    have h3 : D ≤ |D| := le_abs_self D
    nlinarith
  · rintro ⟨i, e⟩ hi
    cases e
    · simp only [decide_eq_false_iff_not]
      intro h'
      exact absurd (h.sign hi h') (by simp)
    · simpa using hi

lemma Spell.sublist {D : ℤ} {p s u} (H : Spell D p s u) {i j : ℕ} {e f}
    (h : [(i, e), (j, f)].Sublist u) : p i + D < p j := by
  have := H.1.sublist h
  simpa using this

lemma pair_sublist {u : W} {a b : ℕ × Bool} (ha : a ∈ u) (hb : b ∈ u) (h : a ≠ b) :
    [a, b].Sublist u ∨ [b, a].Sublist u := by
  induction u with
  | nil => simp at ha
  | cons c u ih =>
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl h
    · exact Or.inl (List.Sublist.cons_cons _ (List.singleton_sublist.2 hb'))
    · exact Or.inr (List.Sublist.cons_cons _ (List.singleton_sublist.2 ha'))
    · exact (ih ha' hb').imp (fun h => h.cons _) (fun h => h.cons _)

/-- Two different letters: which comes first is visible. -/
lemma Spell.lt_or {D : ℤ} {p s u} (H : Spell D p s u) {i j : ℕ} (hi : i ∈ ks u)
    (hj : j ∈ ks u) (hij : i ≠ j) : p i + D < p j ∨ p j + D < p i := by
  obtain ⟨e, hi⟩ := mem_ks.1 hi
  obtain ⟨f, hj⟩ := mem_ks.1 hj
  rcases pair_sublist hi hj (by simp [hij]) with h | h
  · exact Or.inl (H.sublist h)
  · exact Or.inr (H.sublist h)

/-- Order between letters is the same for any two spellings of a word. -/
lemma Spell.order {D D' : ℤ} {p s p' s' u} (H : Spell D p s u) (H' : Spell D' p' s' u) {i j : ℕ}
    (hi : i ∈ ks u) (hj : j ∈ ks u) (hij : i ≠ j) :
    (p i + D < p j ∧ p' i + D' < p' j) ∨ (p j + D < p i ∧ p' j + D' < p' i) := by
  obtain ⟨e, hi⟩ := mem_ks.1 hi
  obtain ⟨f, hj⟩ := mem_ks.1 hj
  rcases pair_sublist hi hj (by simp [hij]) with h | h
  · exact Or.inl ⟨H.sublist h, H'.sublist h⟩
  · exact Or.inr ⟨H.sublist h, H'.sublist h⟩

lemma sg_mul_bound {b : Bool} {a B : ℤ} (h : |a| ≤ B) : -B ≤ sg b * a ∧ sg b * a ≤ B := by
  rw [abs_le] at h
  rcases sg_cases b with h' | h' <;> rw [h'] <;> omega

/-- Determinacy: the truth value of `R` depends only on the word, if gaps are large. -/
lemma det {k : ℕ} {R : Set (Fin k → ℤ)} {m B : ℤ} (hm : 0 ≤ m) (hB : 0 ≤ B) (hR : Bd m R)
    {t : Fin k → ℕ × ℤ} (ht : ∀ j, |(t j).2| ≤ B) {u : W} (hu : ∀ j, (t j).1 ∈ ks u)
    {p s p' s'} (H : Spell (m + 2 * B) p s u) (H' : Spell (m + 2 * B) p' s' u) :
    pt p s t ∈ R ↔ pt p' s' t ∈ R := by
  apply hR
  intro i j
  have hs : ∀ i, s (t i).1 = s' (t i).1 := by
    intro i
    obtain ⟨e, he⟩ := mem_ks.1 (hu i)
    rw [H.2 _ he, H'.2 _ he]
  simp only [pt, hs, abs_le]
  by_cases hij : (t i).1 = (t j).1
  · rw [hij]
    constructor
    · constructor <;> intro h <;> linarith
    · intro _; ring
  · have h1 := H.order H' (hu i) (hu j) hij
    have h2 := sg_mul_bound (b := s' (t i).1) (ht i)
    have h3 := sg_mul_bound (b := s' (t j).1) (ht j)
    generalize sg (s' (t i).1) * (t i).2 = a at *
    generalize sg (s' (t j).1) * (t j).2 = b at *
    omega

lemma exB {k : ℕ} (t : Fin k → ℕ × ℤ) : ∃ B, 0 ≤ B ∧ ∀ j, |(t j).2| ≤ B :=
  ⟨∑ j, |(t j).2|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j =>
    Finset.single_le_sum (f := fun j => |(t j).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)⟩

lemma Inv.refl {k : ℕ} {R : Set (Fin k → ℤ)} {m : ℤ} (hm : 0 ≤ m) (hR : Bd m R) (u : W) :
    Inv R u u := by
  intro t ht
  obtain ⟨B, hB, hB'⟩ := exB t
  exact ⟨m + 2 * B, fun p s p' s' H H' => det hm hB hR hB' ht H H'⟩

lemma Inv.symm {k : ℕ} {R : Set (Fin k → ℤ)} {u v : W} (hp : (ks u).Perm (ks v))
    (h : Inv R u v) : Inv R v u := by
  intro t ht
  obtain ⟨D, hD⟩ := h t (fun j => hp.mem_iff.2 (ht j))
  exact ⟨D, fun p s p' s' H H' => (hD _ _ _ _ H' H).symm⟩

lemma Inv.trans {k : ℕ} {R : Set (Fin k → ℤ)} {u v w : W} (hv : Nd v)
    (hp : (ks u).Perm (ks v)) (h : Inv R u v) (h' : Inv R v w) : Inv R u w := by
  intro t ht
  obtain ⟨D, hD⟩ := h t ht
  obtain ⟨D', hD'⟩ := h' t (fun j => hp.mem_iff.1 (ht j))
  refine ⟨max D D', fun p s p' s' H H' => ?_⟩
  obtain ⟨q, r, hq⟩ := exSpell (max D D') hv
  exact (hD _ _ _ _ (H.mono (by omega)) (hq.mono (by omega))).trans
    (hD' _ _ _ _ (hq.mono (by omega)) (H'.mono (by omega)))
