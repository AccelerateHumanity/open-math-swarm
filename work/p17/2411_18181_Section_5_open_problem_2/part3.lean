
/-! ### Substitution of words for letters -/

/-- The word `w`, or its reversal, according to the sign. -/
def ori (b : Bool) (w : W) : W := if b then w else rv w

/-- Substitute the word `σ i` for every letter `i` (reversed for negative letters). -/
def sb (σ : ℕ → W) (u : W) : W := u.flatMap (fun a => ori a.2 (σ a.1))

/-- The words `σ i` have no repeated and no common letters. -/
def Dis (σ : ℕ → W) : Prop :=
  (∀ i, Nd (σ i)) ∧ ∀ i j x, x ∈ ks (σ i) → x ∈ ks (σ j) → i = j

lemma mem_ks_ori {b : Bool} {w : W} {x : ℕ} : x ∈ ks (ori b w) ↔ x ∈ ks w := by
  cases b
  · simp only [ori, Bool.false_eq_true, ite_false, ks_rv, List.mem_reverse]
  · simp [ori]

lemma ks_ori_perm (b : Bool) (w : W) : (ks (ori b w)).Perm (ks w) := by
  cases b
  · simp only [ori, Bool.false_eq_true, ite_false, ks_rv]
    exact List.reverse_perm _
  · simp [ori]

lemma ks_append (u v : W) : ks (u ++ v) = ks u ++ ks v := by simp [ks]

lemma sb_cons (σ : ℕ → W) (a : ℕ × Bool) (u : W) : sb σ (a :: u) = ori a.2 (σ a.1) ++ sb σ u := by
  simp [sb]
lemma sb_nil (σ : ℕ → W) : sb σ [] = [] := rfl
lemma sb_append (σ : ℕ → W) (u v : W) : sb σ (u ++ v) = sb σ u ++ sb σ v := by simp [sb]

lemma mem_sb {σ : ℕ → W} {u : W} {x : ℕ} : x ∈ ks (sb σ u) ↔ ∃ i ∈ ks u, x ∈ ks (σ i) := by
  induction u with
  | nil => simp [sb_nil]
  | cons a u ih =>
    rw [sb_cons, ks_append, List.mem_append, mem_ks_ori, ih]
    simp only [ks, List.map_cons, List.mem_cons, exists_eq_or_imp]

lemma nd_sb {σ : ℕ → W} (hσ : Dis σ) {u : W} (hu : Nd u) : Nd (sb σ u) := by
  induction u with
  | nil => exact List.nodup_nil
  | cons a u ih =>
    have hu' : a.1 ∉ ks u ∧ Nd u := List.nodup_cons.1 hu
    unfold Nd
    rw [sb_cons, ks_append, List.nodup_append]
    refine ⟨(ks_ori_perm _ _).nodup_iff.2 (hσ.1 _), ih hu'.2, ?_⟩
    rintro x hx y hy rfl
    rw [mem_ks_ori] at hx
    obtain ⟨i, hi, hx'⟩ := mem_sb.1 hy
    have := hσ.2 _ _ _ hx hx'
    exact hu'.1 (this ▸ hi)

lemma ks_sb_perm (σ : ℕ → W) {u v : W} (h : (ks u).Perm (ks v)) :
    (ks (sb σ u)).Perm (ks (sb σ v)) := by
  have aux : ∀ u, (ks (sb σ u)).Perm ((ks u).flatMap (fun i => ks (σ i))) := by
    intro u
    induction u with
    | nil => simp [sb_nil]
    | cons a u ih =>
      rw [sb_cons, ks_append]
      simp only [ks, List.map_cons, List.flatMap_cons]
      exact (ks_ori_perm _ _).append ih
  exact (aux u).trans ((h.flatMap_right _).trans (aux v).symm)

lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

/-- Spelling a word after substitution: place the letters of `σ i` near the arrow `i`. -/
lemma spell_sb {σ : ℕ → W} {L M : ℤ} {P : ℕ → ℕ → ℤ} {Q : ℕ → ℕ → Bool} {o : ℕ → ℕ}
    {p : ℕ → ℤ} {s : ℕ → Bool} : ∀ {u : W}, 
    (∀ i ∈ ks u, ∀ x ∈ ks (σ i), o x = i) →
    (∀ i ∈ ks u, Spell L (P i) (Q i) (σ i)) → (∀ i ∈ ks u, ∀ x ∈ ks (σ i), |P i x| ≤ M) →
    Spell (L + 2 * M) p s u →
    Spell L (fun x => p (o x) + sg (s (o x)) * P (o x) x)
      (fun x => if s (o x) then Q (o x) x else ! Q (o x) x) (sb σ u) := by
  intro u
  induction u with
  | nil => intro _ _ _ _; exact ⟨List.Pairwise.nil, by simp [sb_nil]⟩
  | cons a u ih =>
    intro ho hσ hM H
    have hP := List.pairwise_cons.1 H.1
    have H' : Spell (L + 2 * M) p s u := ⟨hP.2, fun b hb => H.2 b (List.mem_cons_of_mem _ hb)⟩
    have IH := ih (fun i hi => ho i (by simp only [ks, List.map_cons, List.mem_cons]; exact Or.inr hi))
      (fun i hi => hσ i (by simp only [ks, List.map_cons, List.mem_cons]; exact Or.inr hi))
      (fun i hi => hM i (by simp only [ks, List.map_cons, List.mem_cons]; exact Or.inr hi)) H'
    have ha : a.1 ∈ ks (a :: u) := by simp
    have sa : s a.1 = a.2 := H.2 a (by simp)
    have key : Spell L (fun x => p (o x) + sg (s (o x)) * P (o x) x)
      (fun x => if s (o x) then Q (o x) x else ! Q (o x) x) (ori a.2 (σ a.1)) := by
      have h1 := hσ _ ha
      have h2 : ∀ b ∈ σ a.1, o b.1 = a.1 := fun b hb => ho _ ha _ (List.mem_map_of_mem hb)
      cases h3 : a.2
      · simp only [ori, Bool.false_eq_true, ite_false, rv]
        constructor
        · rw [List.pairwise_reverse, List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ h1.1
          intro b c hb hc hbc
          simp only [h2 b hb, h2 c hc, sa, h3, sg]
          simp
          linarith
        · intro b hb
          simp only [List.mem_reverse, List.mem_map] at hb
          obtain ⟨c, hc, rfl⟩ := hb
          simp [h2 c hc, sa, h3, h1.2 c hc]
      · simp only [ori, ite_true]
        constructor
        · refine List.Pairwise.imp_of_mem ?_ h1.1
          intro b c hb hc hbc
          simp only [h2 b hb, h2 c hc, sa, h3, sg]
          simp
          linarith
        · intro b hb
          simp [h2 b hb, sa, h3, h1.2 b hb]
    rw [sb_cons]
    refine ⟨List.pairwise_append.2 ⟨key.1, IH.1, ?_⟩, ?_⟩
    · intro b hb c hc
      have hb' : b.1 ∈ ks (σ a.1) := mem_ks_ori.1 (List.mem_map_of_mem hb)
      obtain ⟨i, hi, hc'⟩ := mem_sb.1 (List.mem_map_of_mem (f := Prod.fst) hc)
      have hi' : i ∈ ks (a :: u) := by simp only [ks, List.map_cons, List.mem_cons]; exact Or.inr hi
      obtain ⟨e, he⟩ := mem_ks.1 hi
      have := hP.1 _ he
      simp only [ho _ ha _ hb', ho _ hi' _ hc']
      have h1 := sg_mul_bound (b := s a.1) (hM _ ha _ hb')
      have h2 := sg_mul_bound (b := s i) (hM _ hi' _ hc')
      simp only at this
      omega
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact key.2 b hb
      · exact IH.2 b hb

lemma sg_ite (a b : Bool) : sg (if a then b else !b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

/-- An equivalence relation on words that is compatible with substitution. -/
structure Good (E : W → W → Prop) : Prop where
  nd : ∀ {u v}, E u v → Nd u
  perm : ∀ {u v}, E u v → (ks u).Perm (ks v)
  refl : ∀ {u}, Nd u → E u u
  symm : ∀ {u v}, E u v → E v u
  trans : ∀ {u v w}, E u v → E v w → E u w
  subst : ∀ {σ : ℕ → W}, Dis σ → ∀ {u v}, E u v → E (sb σ u) (sb σ v)

lemma good_E {V : RelFamily} (hV : V ≤ span (single ltRel)) : Good (E V) where
  nd h := h.1
  perm h := h.2.1
  refl := by
    intro u hu
    refine ⟨hu, List.Perm.refl _, fun k R hR => ?_⟩
    obtain ⟨m, hm, hb⟩ := exists_bd (hV k hR)
    exact Inv.refl hm hb u
  symm := by
    intro u v h
    exact ⟨h.2.1.nodup_iff.1 h.1, h.2.1.symm, fun k R hR => (h.2.2 k R hR).symm h.2.1⟩
  trans := by
    intro u v w h h'
    exact ⟨h.1, h.2.1.trans h'.2.1, fun k R hR =>
      (h.2.2 k R hR).trans h'.1 h.2.1 (h'.2.2 k R hR)⟩
  subst := by
    classical
    intro σ hσ u v h
    refine ⟨nd_sb hσ h.1, ks_sb_perm σ h.2.1, fun k R hR t ht => ?_⟩
    obtain ⟨m, hm, hb⟩ := exists_bd (hV k hR)
    obtain ⟨B, hB, hB'⟩ := exB t
    choose P Q hPQ using fun i => exSpell (m + 2 * B) (hσ.1 i)
    let o : ℕ → ℕ := fun x => if h : ∃ i, x ∈ ks (σ i) then h.choose else 0
    have ho : ∀ i, ∀ x ∈ ks (σ i), o x = i := by
      intro i x hx
      have h : ∃ i, x ∈ ks (σ i) := ⟨i, hx⟩
      simp only [o, dite_eq_left h]
      exact hσ.2 _ _ _ h.choose_spec hx
    -- a bound for all offsets
    let M : ℤ := ∑ i ∈ (ks u).toFinset, ∑ x ∈ (ks (σ i)).toFinset, |P i x|
    have hM : ∀ i ∈ ks u, ∀ x ∈ ks (σ i), |P i x| ≤ M := by
      intro i hi x hx
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ x ∈ (ks (σ i)).toFinset, |P i x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (List.mem_toFinset.2 hi))
      exact Finset.single_le_sum (f := fun x => |P i x|) (fun _ _ => abs_nonneg _)
        (List.mem_toFinset.2 hx)
    let t' : Fin k → ℕ × ℤ := fun j => (o (t j).1,
      P (o (t j).1) (t j).1 + sg (Q (o (t j).1) (t j).1) * (t j).2)
    have ht' : ∀ j, (t' j).1 ∈ ks u := by
      intro j
      obtain ⟨i, hi, hx⟩ := mem_sb.1 (ht j)
      simp only [t', ho i _ hx]
      exact hi
    obtain ⟨D, hD⟩ := h.2.2 k R hR t' ht'
    obtain ⟨q, r, hq⟩ := exSpell (max D (m + 2 * B + 2 * M)) h.1
    have hv : Nd v := h.2.1.nodup_iff.1 h.1
    obtain ⟨q', r', hq'⟩ := exSpell (max D (m + 2 * B + 2 * M)) hv
    have e := hD _ _ _ _ (hq.mono (by omega)) (hq'.mono (by omega))
    have conv : ∀ q r, pt q r t' = pt (fun x => q (o x) + sg (r (o x)) * P (o x) x)
        (fun x => if r (o x) then Q (o x) x else ! Q (o x) x) t := by
      intro q r
      funext j
      simp only [pt, t', sg_ite]
      ring
    rw [conv, conv] at e
    have s1 := spell_sb (σ := σ) (o := o) (P := P) (Q := Q) (M := M) (fun i _ => ho i)
      (fun i _ => hPQ i) hM (hq.mono (le_max_right _ _))
    have s2 := spell_sb (σ := σ) (o := o) (P := P) (Q := Q) (M := M) (fun i _ => ho i)
      (fun i _ => hPQ i) (fun i hi => hM i (h.2.1.mem_iff.2 hi)) (hq'.mono (le_max_right _ _))
    have ht2 : ∀ j, (t j).1 ∈ ks (sb σ v) := fun j => (ks_sb_perm σ h.2.1).mem_iff.1 (ht j)
    refine ⟨m + 2 * B, fun p s p' s' H H' => ?_⟩
    exact (det hm hB hb hB' ht H s1).trans (e.trans (det hm hB hb hB' ht2 s2 H'))
