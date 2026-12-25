import Mathlib

namespace Swarm

open Finset

/-- A family of rooted sets on `V`: a set of pairs `(A, r)`, where the stem `A ⊆ V` does not
contain the root `r` (Definition 1.2 of arXiv:2511.19833). -/
def IsRootedFamily {V : Type*} (R : Set (Finset V × V)) : Prop :=
  ∀ p ∈ R, p.2 ∉ p.1

/-- The family `R` of rooted sets represents (generates) the set family `C`: a set `F ⊆ V` is in `C`
iff for every rooted set `(A, r)` of `R`, `A ⊆ F` implies `r ∈ F` (Lemma 1.3 of the paper). -/
def Represents {V : Type*} (R : Set (Finset V × V)) (C : Finset (Finset V)) : Prop :=
  ∀ F : Finset V, F ∈ C ↔ ∀ p ∈ R, p.1 ⊆ F → p.2 ∈ F

/-- Every element of `V` is the root of at most one rooted set of `R`. -/
def UniqueRoots {V : Type*} (R : Set (Finset V × V)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, p.2 = q.2 → p = q

/-- The degree of `u` in `C`: the number of members of `C` that contain `u`. -/
def deg {V : Type*} [DecidableEq V] (C : Finset (Finset V)) (u : V) : ℕ :=
  (C.filter (fun F => u ∈ F)).card

/-- `C` is average-rare: the average over `u ∈ V` of `deg u / |C|` is at most `1/2`. -/
def AverageRare {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Finset V)) : Prop :=
  (∑ u : V, (deg C u : ℚ) / (C.card : ℚ)) / (Fintype.card V : ℚ) ≤ 1 / 2

/-- Conjecture 6.1 of M. Hachimori and K. Kashiwabara, "Average-Rare Order Ideals in Functional
Preorders", arXiv:2511.19833: let `C` be an intersection-closed family on a finite ground set `V`
that contains the empty set and admits a rooted-set representation in which every element of `V` is
the root of at most one rooted set. Then `C` is average-rare. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Finset (Finset V)),
    (∀ F ∈ C, ∀ G ∈ C, F ∩ G ∈ C) →
    ∅ ∈ C →
    (∃ R : Set (Finset V × V), IsRootedFamily R ∧ UniqueRoots R ∧ Represents R C) →
    AverageRare C

section Digraph

variable {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop)

/-- `S` is good for the digraph `E` if every vertex of `S` has an out-neighbour in `S`. -/
def Good (S : Finset V) : Prop := ∀ v ∈ S, ∃ w ∈ S, E v w

/-- The state of the greedy walk from `v` outside `S`: visited set `W`, current vertex `u`. -/
structure Walk (S : Finset V) (v : V) (W : Finset V) (u : V) : Prop where
  hv : v ∈ W
  hu : u ∈ W
  disj : ∀ x ∈ W, x ∉ S
  next : ∀ q ∈ W, q ≠ u → ∃ x ∈ W, E q x
  noback : ∀ q ∈ W, q ≠ u → ¬ E q v
  pred : ∀ x ∈ W, x ≠ v → ∃ q ∈ W, q ≠ u ∧ E q x
  cascade : ∀ S' : Finset V, Good E S' → S' ⊆ S ∪ W → u ∉ S' → S' ⊆ S
  start : u = v → W = {v}

/-- The greedy walk can be continued until the current vertex has an out-neighbour in `S ∪ W`. -/
lemma walk_stops (hE : ∀ v, ∃ w, E v w) (S : Finset V) (v : V) :
    ∀ (n : ℕ) (W : Finset V) (u : V), Fintype.card V - W.card = n → Walk E S v W u →
      ∃ W' u', Walk E S v W' u' ∧ ∃ x ∈ S ∪ W', E u' x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W u hn h
    by_cases hx : ∃ x ∈ S ∪ W, E u x
    · exact ⟨W, u, h, hx⟩
    · push Not at hx
      obtain ⟨u', hu'⟩ := hE u
      have hnot : u' ∉ S ∪ W := fun hmem => hx u' hmem hu'
      have hS : u' ∉ S := fun hh => hnot (mem_union_left _ hh)
      have hW : u' ∉ W := fun hh => hnot (mem_union_right _ hh)
      have huu : u ≠ u' := fun hh => hW (hh ▸ h.hu)
      have hcard : (insert u' W).card = W.card + 1 := card_insert_of_notMem hW
      have hle : (insert u' W).card ≤ Fintype.card V := card_le_univ _
      refine ih (Fintype.card V - (insert u' W).card) (by omega) (insert u' W) u' rfl ?_
      refine ⟨mem_insert_of_mem h.hv, mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hxm
        rcases mem_insert.1 hxm with rfl | hxm
        · exact hS
        · exact h.disj x hxm
      · intro q hq hqu
        rcases mem_insert.1 hq with hq | hq
        · exact absurd hq hqu
        · by_cases hqq : q = u
          · subst hqq
            exact ⟨u', mem_insert_self _ _, hu'⟩
          · obtain ⟨x, hxW, hxE⟩ := h.next q hq hqq
            exact ⟨x, mem_insert_of_mem hxW, hxE⟩
      · intro q hq hqu
        rcases mem_insert.1 hq with hq | hq
        · exact absurd hq hqu
        · by_cases hqq : q = u
          · subst hqq
            exact hx v (mem_union_right _ h.hv)
          · exact h.noback q hq hqq
      · intro x hxm hxv
        rcases mem_insert.1 hxm with rfl | hxm
        · exact ⟨u, mem_insert_of_mem h.hu, huu, hu'⟩
        · obtain ⟨q, hq, _, hqE⟩ := h.pred x hxm hxv
          exact ⟨q, mem_insert_of_mem hq, fun hh => hW (hh ▸ hq), hqE⟩
      · intro S' hS' hsub hnu'
        have hsub' : S' ⊆ S ∪ W := by
          intro y hy
          rcases mem_union.1 (hsub hy) with hy1 | hy1
          · exact mem_union_left _ hy1
          · rcases mem_insert.1 hy1 with rfl | hy1
            · exact absurd hy hnu'
            · exact mem_union_right _ hy1
        refine h.cascade S' hS' hsub' ?_
        intro huS
        obtain ⟨w, hw, hwE⟩ := hS' u huS
        exact hx w (hsub' hw) hwE
      · intro hh
        exact absurd (hh ▸ h.hv) hW

/-- The pairs `(T, p)` that receive `(S, v)` in the injection. -/
def Link (a b : Finset V × V) : Prop :=
  Good E b.1 ∧ b.2 ∈ b.1 ∧ ¬ Good E (b.1.erase b.2) ∧ a.1 ⊆ b.1.erase b.2 ∧
  (∀ S' : Finset V, Good E S' → S' ⊆ b.1.erase b.2 → S' ⊆ a.1) ∧
  (a.2 ∈ b.1 \ a.1) ∧
  (∀ q ∈ b.1 \ a.1, q ≠ b.2 → ¬ E q a.2) ∧
  (∀ x ∈ b.1 \ a.1, x ≠ a.2 → ∃ q ∈ b.1 \ a.1, q ≠ b.2 ∧ E q x)

lemma exists_link (hE : ∀ v, ∃ w, E v w) (S : Finset V) (v : V) (hS : Good E S) (hv : v ∉ S)
    (hbad : ¬ Good E (insert v S)) : ∃ b, Link E (S, v) b := by
  have hno : ∀ x ∈ insert v S, ¬ E v x := by
    intro x hx hEx
    apply hbad
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨x, hx, hEx⟩
    · obtain ⟨w, hw, hwE⟩ := hS y hy
      exact ⟨w, mem_insert_of_mem hw, hwE⟩
  have h0 : Walk E S v {v} v := by
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
    · intro x hx; rw [mem_singleton.1 hx]; exact hv
    · intro q hq hqv; exact absurd (mem_singleton.1 hq) hqv
    · intro q hq hqv; exact absurd (mem_singleton.1 hq) hqv
    · intro q hq hqv; exact absurd (mem_singleton.1 hq) hqv
    · intro S' _ hsub hvS' y hy
      rcases mem_union.1 (hsub hy) with h | h
      · exact h
      · rw [mem_singleton.1 h] at hy; exact absurd hy hvS'
  obtain ⟨W, p, h, x, hx, hxE⟩ := walk_stops E hE S v _ {v} v rfl h0
  have hpv : v ≠ p := by
    intro hh
    have hW := h.start hh.symm
    subst hh
    rw [hW] at hx
    refine hno x ?_ hxE
    rcases mem_union.1 hx with h1 | h1
    · exact mem_insert_of_mem h1
    · rw [mem_singleton.1 h1]; exact mem_insert_self _ _
  have hdiff : (S ∪ W) \ S = W := by
    ext y
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1; exact ⟨Or.inr h1, h.disj y h1⟩
  have hcas : ∀ S' : Finset V, Good E S' → S' ⊆ (S ∪ W).erase p → S' ⊆ S := by
    intro S' hS' hsub
    exact h.cascade S' hS' (hsub.trans (erase_subset _ _))
      (fun hp => (mem_erase.1 (hsub hp)).1 rfl)
  refine ⟨(S ∪ W, p), ?_, mem_union_right _ h.hu, ?_, ?_, hcas, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨w, hw, hwE⟩ := hS y hy
      exact ⟨w, mem_union_left _ hw, hwE⟩
    · by_cases hyp : y = p
      · subst hyp; exact ⟨x, hx, hxE⟩
      · obtain ⟨w, hw, hwE⟩ := h.next y hy hyp
        exact ⟨w, mem_union_right _ hw, hwE⟩
  · intro hg
    exact hv (hcas _ hg (Subset.refl _) (mem_erase.2 ⟨hpv, mem_union_right _ h.hv⟩))
  · intro y hy
    refine mem_erase.2 ⟨?_, mem_union_left _ hy⟩
    intro hh
    have hh' : y = p := hh
    rw [hh'] at hy
    exact h.disj p h.hu hy
  · simp only [hdiff]; exact h.hv
  · simp only [hdiff]; exact h.noback
  · simp only [hdiff]; exact h.pred

omit [Fintype V] in
lemma link_injective {a a' b : Finset V × V} (ha : Good E a.1) (ha' : Good E a'.1)
    (h : Link E a b) (h' : Link E a' b) : a = a' := by
  obtain ⟨S, v⟩ := a
  obtain ⟨S', v'⟩ := a'
  obtain ⟨-, -, -, h1, h2, h3, -, h5⟩ := h
  obtain ⟨-, -, -, h1', h2', h3', h4', -⟩ := h'
  have hSS : S = S' := Subset.antisymm (h2' S ha h1) (h2 S' ha' h1')
  subst hSS
  have hvv : v = v' := by
    by_contra hne
    obtain ⟨q, hq, hqp, hqE⟩ := h5 v' h3' (Ne.symm hne)
    exact h4' q hq hqp hqE
  rw [hvv]

open Classical in
/-- Good sets contain on average at least half of the vertices. -/
theorem good_average (hE : ∀ v, ∃ w, E v w) :
    ∑ S ∈ univ.filter (fun S : Finset V => Good E S), Sᶜ.card ≤
      ∑ S ∈ univ.filter (fun S : Finset V => Good E S), S.card := by
  set G := univ.filter (fun S : Finset V => Good E S) with hG
  have memG : ∀ S, S ∈ G ↔ Good E S := by intro S; simp [hG]
  let P : Finset (Finset V × V) := univ.filter (fun a => Good E a.1 ∧ a.2 ∉ a.1)
  let Q : Finset (Finset V × V) := univ.filter (fun a => Good E a.1 ∧ a.2 ∈ a.1)
  have hP : ∑ S ∈ G, Sᶜ.card = P.card := by
    rw [← card_sigma]
    refine card_bij' (fun x _ => (x.1, x.2)) (fun a _ => ⟨a.1, a.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simpa [P, memG] using hx
    · intro a ha; simpa [P, memG] using ha
    · intro x _; rfl
    · intro a _; rfl
  have hQ : ∑ S ∈ G, S.card = Q.card := by
    rw [← card_sigma]
    refine card_bij' (fun x _ => (x.1, x.2)) (fun a _ => ⟨a.1, a.2⟩) ?_ ?_ ?_ ?_
    · intro x hx; simpa [Q, memG] using hx
    · intro a ha; simpa [Q, memG] using ha
    · intro x _; rfl
    · intro a _; rfl
  rw [hP, hQ]
  have hex : ∀ a : Finset V × V, ∃ b : Finset V × V, a ∈ P →
      ((Good E (insert a.2 a.1) ∧ b = (insert a.2 a.1, a.2)) ∨
        (¬ Good E (insert a.2 a.1) ∧ Link E a b)) := by
    intro a
    by_cases ha : a ∈ P
    · have ha' : Good E a.1 ∧ a.2 ∉ a.1 := by simpa [P] using ha
      by_cases hg : Good E (insert a.2 a.1)
      · exact ⟨_, fun _ => Or.inl ⟨hg, rfl⟩⟩
      · obtain ⟨b, hb⟩ := exists_link E hE a.1 a.2 ha'.1 ha'.2 hg
        exact ⟨b, fun _ => Or.inr ⟨hg, hb⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose f hf using hex
  refine card_le_card_of_injOn f ?_ ?_
  · intro a ha
    have ha1 : a ∈ P := ha
    have : f a ∈ Q := by
      rcases hf a ha1 with ⟨hg, hb⟩ | ⟨_, hb⟩
      · rw [hb]; simp [Q, hg]
      · simp [Q, hb.1, hb.2.1]
    exact this
  · intro a ha a' ha' heq0
    have heq : f a = f a' := heq0
    have ha1 : a ∈ P := ha
    have ha1' : a' ∈ P := ha'
    have ga : Good E a.1 ∧ a.2 ∉ a.1 := by simpa [P] using ha1
    have ga' : Good E a'.1 ∧ a'.2 ∉ a'.1 := by simpa [P] using ha1'
    rcases hf a ha1 with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases hf a' ha1' with ⟨_, hb'⟩ | ⟨_, hb'⟩
    · rw [hb, hb'] at heq
      have h2 : a.2 = a'.2 := (Prod.ext_iff.1 heq).2
      have h1 : insert a.2 a.1 = insert a'.2 a'.1 := (Prod.ext_iff.1 heq).1
      have h3 : a.1 = a'.1 := by
        rw [← erase_insert ga.2, ← erase_insert ga'.2, h1, h2]
      exact Prod.ext h3 h2
    · exfalso
      rw [← heq, hb] at hb'
      exact hb'.2.2.1 (by simpa [erase_insert ga.2] using ga.1)
    · exfalso
      rw [heq, hb'] at hb
      exact hb.2.2.1 (by simpa [erase_insert ga'.2] using ga'.1)
    · rw [← heq] at hb'
      exact link_injective E ga.1 ga'.1 hb hb'

end Digraph

theorem solution : Statement := by
  classical
  intro V _ _ C _ hempty ⟨R, _, huniq, hrep⟩
  let E : V → V → Prop := fun v w => ∀ A, (A, v) ∈ R → w ∈ A
  have hE : ∀ v, ∃ w, E v w := by
    intro v
    by_cases h : ∃ A, (A, v) ∈ R
    · obtain ⟨A, hA⟩ := h
      have hne : A.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        exact absurd ((hrep ∅).1 hempty _ hA (Subset.refl _)) (notMem_empty _)
      obtain ⟨w, hw⟩ := hne
      refine ⟨w, fun B hB => ?_⟩
      have := huniq _ hA _ hB rfl
      have hAB : A = B := congrArg Prod.fst this
      exact hAB ▸ hw
    · exact ⟨v, fun A hA => absurd ⟨A, hA⟩ h⟩
  have hgood : ∀ F : Finset V, F ∈ C ↔ Good E Fᶜ := by
    intro F
    rw [hrep F]
    constructor
    · intro h v hv
      by_cases hr : ∃ A, (A, v) ∈ R
      · obtain ⟨A, hA⟩ := hr
        have hns : ¬ A ⊆ F := fun hs => (mem_compl.1 hv) (h _ hA hs)
        obtain ⟨w, hwA, hwF⟩ := not_subset.1 hns
        refine ⟨w, mem_compl.2 hwF, fun B hB => ?_⟩
        have := huniq _ hA _ hB rfl
        have hAB : A = B := congrArg Prod.fst this
        exact hAB ▸ hwA
      · exact ⟨v, hv, fun A hA => absurd ⟨A, hA⟩ hr⟩
    · rintro h ⟨A, r⟩ hp hsub
      by_contra hr
      obtain ⟨w, hw, hwE⟩ := h r (mem_compl.2 hr)
      exact (mem_compl.1 hw) (hsub (hwE A hp))
  have key : ∑ F ∈ C, F.card ≤ ∑ F ∈ C, Fᶜ.card := by
    have h := good_average E hE
    have e1 : ∀ g : Finset V → ℕ,
        ∑ S ∈ univ.filter (fun S : Finset V => Good E S), g S = ∑ F ∈ C, g Fᶜ := by
      intro g
      refine (sum_bij' (fun F _ => Fᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_ ?_).symm
      · intro F hF; simpa using (hgood F).1 hF
      · intro S hS
        rw [hgood, compl_compl]
        simpa using hS
      · intro F _; exact compl_compl F
      · intro S _; exact compl_compl S
      · intro F _; rfl
    rw [e1 (fun S => Sᶜ.card), e1 (fun S => S.card)] at h
    simpa using h
  have key2 : 2 * ∑ F ∈ C, F.card ≤ C.card * Fintype.card V := by
    have : ∑ F ∈ C, F.card + ∑ F ∈ C, Fᶜ.card = C.card * Fintype.card V := by
      rw [← sum_add_distrib, sum_congr rfl (fun F _ => card_add_card_compl F), sum_const,
        smul_eq_mul]
    omega
  have hdeg : ∑ u : V, deg C u = ∑ F ∈ C, F.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset V)) (t := C) (fun u F => u ∈ F)
    simpa [deg, bipartiteAbove, bipartiteBelow] using h
  unfold AverageRare
  have hC : (0 : ℚ) < C.card := by exact_mod_cast card_pos.2 ⟨∅, hempty⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · rw [h0]; norm_num
  · have hV : (0 : ℚ) < Fintype.card V := by exact_mod_cast h0
    rw [← sum_div, div_div, div_le_div_iff₀ (mul_pos hC hV) (by norm_num), ← Nat.cast_sum, hdeg]
    have : ((2 * ∑ F ∈ C, F.card : ℕ) : ℚ) ≤ ((C.card * Fintype.card V : ℕ) : ℚ) := by
      exact_mod_cast key2
    push_cast at this ⊢
    linarith

end Swarm
