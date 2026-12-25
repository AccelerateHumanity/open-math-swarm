import Mathlib

namespace Swarm

open Finset

section RankFunctions

variable {α : Type*} [DecidableEq α]

/-- The union of the blocks of a list. -/
def un (L : List (Finset α)) : Finset α := L.foldr (· ∪ ·) ∅

@[simp] lemma un_nil : un ([] : List (Finset α)) = ∅ := rfl
@[simp] lemma un_cons (B : Finset α) (L : List (Finset α)) : un (B :: L) = B ∪ un L := rfl
lemma mem_un {a : α} {L : List (Finset α)} : a ∈ un L ↔ ∃ B ∈ L, a ∈ B := by
  induction L with
  | nil => simp
  | cons B L ih => simp [ih]
@[simp] lemma un_append (L M : List (Finset α)) : un (L ++ M) = un L ∪ un M := by
  ext a; simp only [mem_un, mem_union, List.mem_append]; aesop

/-- `L` lists the blocks of an ordered set partition of `S`. -/
def IsComp (S : Finset α) (L : List (Finset α)) : Prop :=
  (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ un L = S

/-- The finite set of all ordered set partitions of `S`. -/
def comps (S : Finset α) : Finset (List (Finset α)) :=
  if S = ∅ then {[]} else
    (S.powerset.erase ∅).attach.biUnion fun A => (comps (S \ A.1)).image (A.1 :: ·)
termination_by S.card
decreasing_by
  have h := A.2
  simp only [mem_erase, mem_powerset] at h
  apply card_lt_card
  refine ⟨sdiff_subset, fun hh => h.1 ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  exact (mem_sdiff.1 (hh (h.2 hx))).2 hx

lemma comps_empty : comps (∅ : Finset α) = {[]} := by rw [comps]; simp

lemma disjoint_un {B : Finset α} {L : List (Finset α)} :
    Disjoint B (un L) ↔ ∀ C ∈ L, Disjoint B C := by
  induction L with
  | nil => simp
  | cons C L ih => simp [ih]

lemma isComp_cons {S B : Finset α} {L : List (Finset α)} :
    IsComp S (B :: L) ↔ B.Nonempty ∧ B ⊆ S ∧ IsComp (S \ B) L := by
  unfold IsComp
  rw [List.pairwise_cons, ← disjoint_un, un_cons]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, rfl⟩
    refine ⟨h1 B (by simp), subset_union_left, fun C hC => h1 C (by simp [hC]), h3, ?_⟩
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint h2.symm]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ⟨?_, h4⟩, ?_⟩
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · exact h1
      · exact h3 C hC
    · rw [h5]; exact disjoint_sdiff
    · rw [h5]; exact union_sdiff_of_subset h2

lemma mem_comps {S : Finset α} {L : List (Finset α)} : L ∈ comps S ↔ IsComp S L := by
  induction L generalizing S with
  | nil =>
    rw [comps]
    by_cases h : S = ∅
    · simp [h, IsComp]
    · simp [h, IsComp, Ne.symm h]
  | cons B L ih =>
    rw [comps, isComp_cons]
    by_cases h : S = ∅
    · subst h
      simp only [ite_true, mem_singleton, reduceCtorEq, false_iff]
      rintro ⟨h1, h2, -⟩
      exact h1.ne_empty (subset_empty.1 h2)
    · rw [ite_eq_right h]
      simp only [mem_biUnion, mem_attach, true_and, mem_image, List.cons.injEq, Subtype.exists,
        mem_erase, mem_powerset]
      constructor
      · rintro ⟨A, ⟨h1, h2⟩, L', h3, rfl, rfl⟩
        exact ⟨nonempty_iff_ne_empty.2 h1, h2, ih.1 h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨B, ⟨h1.ne_empty, h2⟩, L, ih.2 h3, rfl, rfl⟩

lemma sum_comps {S : Finset α} (hS : S ≠ ∅) (f : List (Finset α) → ℚ) :
    ∑ L ∈ comps S, f L = ∑ A ∈ S.powerset.erase ∅, ∑ L ∈ comps (S \ A), f (A :: L) := by
  rw [comps, ite_eq_right hS, sum_biUnion]
  · rw [← sum_attach (S.powerset.erase ∅)]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_image]
    intro x _ y _ h
    simpa using h
  · intro A _ B _ hAB
    rw [Function.onFun, disjoint_left]
    intro L h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨x, -, rfl⟩ := h1
    obtain ⟨y, -, h⟩ := h2
    simp only [List.cons.injEq] at h
    exact hAB (Subtype.ext h.1.symm)

/-- Rank functions of matroids, on finite sets. -/
structure IsRk (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ X Y, X ⊆ Y → r X ≤ r Y
  ins : ∀ e X, r (insert e X) ≤ r X + 1
  sub : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y

variable {r : Finset α → ℕ}

lemma IsRk.up (h : IsRk r) {X X' : Finset α} (hX : X ⊆ X') {e : α}
    (he : r (insert e X) = r X) : r (insert e X') = r X' := by
  have h1 := h.sub (insert e X) X'
  have h2 : insert e X ∪ X' = insert e X' := by
    ext a; simp only [mem_union, mem_insert]; have := @hX a; tauto
  have h3 := h.mono X (insert e X ∩ X') (subset_inter (subset_insert _ _) hX)
  have h4 := h.mono X' (insert e X') (subset_insert _ _)
  rw [h2] at h1
  omega

lemma IsRk.clos (h : IsRk r) (X Y : Finset α) (hY : ∀ e ∈ Y, r (insert e X) = r X) :
    r (X ∪ Y) = r X := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert e Y he ih =>
    have h1 := ih fun a ha => hY a (mem_insert_of_mem ha)
    have h2 := h.up (X := X) (X' := X ∪ Y) subset_union_left (hY e (mem_insert_self _ _))
    rw [union_insert, h2, h1]

lemma IsRk.union_le (h : IsRk r) (X Y : Finset α) : r (X ∪ Y) ≤ r X + Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert e Y he ih =>
    have := h.ins e (X ∪ Y)
    rw [union_insert, card_insert_of_notMem he]
    omega

variable (r) in
/-- The nonloops in `B` after contraction of `T`. -/
def nl (T B : Finset α) : Finset α := B.filter fun e => r T < r (insert e T)

variable (r) in
/-- The minor on `B` after contraction of `T` has exactly one basis. -/
def tv (T B : Finset α) : Prop := r (T ∪ B) = r T + (nl r T B).card

instance (T B : Finset α) : Decidable (tv r T B) := by unfold tv; infer_instance

variable (r) in
/-- Genericity of a list of blocks (heaviest first), as a number 0 or 1. -/
def G : Finset α → List (Finset α) → ℚ
  | _, [] => 1
  | T, B :: L => (if tv r T B then 1 else 0) * G (T ∪ B) L

lemma G_append (T : Finset α) (L M : List (Finset α)) :
    G r T (L ++ M) = G r T L * G r (T ∪ un L) M := by
  induction L generalizing T with
  | nil => simp [G]
  | cons B L ih => simp [G, ih, union_assoc]

variable (r) in
/-- Bases of the minor on `S` after contraction of `T`. -/
def bs (T S : Finset α) : Finset (Finset α) :=
  S.powerset.filter fun X => r (T ∪ X) = r T + X.card ∧ r (T ∪ S) = r T + X.card

variable (r) in
/-- Loops of the minor on `S` after contraction of `T`. -/
def lp (T S : Finset α) : Finset α := S.filter fun e => r (insert e T) = r T

lemma mem_bs {T S X : Finset α} : X ∈ bs r T S ↔
    X ⊆ S ∧ r (T ∪ X) = r T + X.card ∧ r (T ∪ S) = r T + X.card := by simp [bs]

lemma IsRk.indep_sub (h : IsRk r) {T X Y : Finset α} (hX : r (T ∪ X) = r T + X.card)
    (hY : Y ⊆ X) : r (T ∪ Y) = r T + Y.card := by
  have h1 := h.union_le (T ∪ Y) (X \ Y)
  have h2 := h.union_le T Y
  have h3 : T ∪ Y ∪ X \ Y = T ∪ X := by rw [union_assoc, union_sdiff_of_subset hY]
  have h4 := card_sdiff_add_card_eq_card hY
  rw [h3] at h1
  omega

lemma IsRk.nl_iff (h : IsRk r) {T B : Finset α} {e : α} :
    e ∈ nl r T B ↔ e ∈ B ∧ r (insert e T) ≠ r T := by
  have := h.mono T (insert e T) (subset_insert _ _)
  simp only [nl, mem_filter]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by omega⟩
  · rintro ⟨a, b⟩; exact ⟨a, by omega⟩

lemma IsRk.basis_nonloop (h : IsRk r) {T X : Finset α} (hX : r (T ∪ X) = r T + X.card)
    {e : α} (he : e ∈ X) : r (insert e T) = r T + 1 := by
  have := h.indep_sub hX (singleton_subset_iff.2 he)
  rwa [card_singleton, union_comm, singleton_union] at this

lemma IsRk.basis_inter (h : IsRk r) {T S X A : Finset α} (hX : X ∈ bs r T S)
    (hA : A ⊆ X ∪ lp r T S) : X ∩ A = nl r T A := by
  ext e
  rw [h.nl_iff, mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by have := h.basis_nonloop (mem_bs.1 hX).2.1 h1; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rcases mem_union.1 (hA h1) with h3 | h3
    · exact h3
    · exact absurd (mem_filter.1 h3).2 h2

lemma IsRk.rk_nl (h : IsRk r) (T A Y : Finset α) :
    r (T ∪ (nl r T A ∪ Y)) = r (T ∪ A ∪ Y) := by
  have h1 := h.clos (T ∪ (nl r T A ∪ Y)) A ?_
  · rw [← h1]; congr 1
    ext e; have := h.nl_iff (T := T) (B := A) (e := e); simp only [mem_union]; tauto
  · intro e he
    by_cases h2 : r (insert e T) = r T
    · exact h.up subset_union_left h2
    · have : e ∈ nl r T A := h.nl_iff.2 ⟨he, h2⟩
      rw [insert_eq_self.2]; simp [this]

lemma IsRk.count (h : IsRk r) {T S A : Finset α} (hA : A ⊆ S) :
    (if tv r T A then 1 else 0) * ((bs r (T ∪ A) (S \ A)).card : ℚ) =
      ((bs r T S).filter fun X => A ⊆ X ∪ lp r T S).card := by
  have hTS : T ∪ A ∪ S \ A = T ∪ S := by rw [union_assoc, union_sdiff_of_subset hA]
  by_cases ht : tv r T A
  · rw [ite_eq_left ht, one_mul]
    norm_cast
    symm
    unfold tv at ht
    refine card_nbij' (fun X => X \ A) (fun Y => nl r T A ∪ Y) ?_ ?_ ?_ ?_
    · intro X hX
      simp only [coe_filter, Set.mem_ofPred_eq] at hX
      obtain ⟨hX, hAX⟩ := hX
      have h1 := h.basis_inter hX hAX
      obtain ⟨hs, h2, h3⟩ := mem_bs.1 hX
      have h4 : (X \ A).card + (X ∩ A).card = X.card := card_sdiff_add_card_inter X A
      rw [h1] at h4
      have h5 := h.union_le (T ∪ A) (X \ A)
      have h6 := h.mono (T ∪ X) (T ∪ A ∪ X \ A) (by
        intro e; simp only [mem_union, mem_sdiff]; tauto)
      simp only [mem_coe]
      rw [mem_bs, hTS]
      exact ⟨sdiff_subset_sdiff hs subset_rfl, by omega, by omega⟩
    · intro Y hY
      simp only [mem_coe] at hY
      obtain ⟨hs, h2, h3⟩ := mem_bs.1 hY
      rw [hTS] at h3
      have hd : Disjoint (nl r T A) Y := by
        rw [disjoint_left]; intro e he hy
        exact (mem_sdiff.1 (hs hy)).2 (h.nl_iff.1 he).1
      simp only [coe_filter, Set.mem_ofPred_eq]
      rw [mem_bs, card_union_of_disjoint hd, h.rk_nl]
      refine ⟨⟨?_, by omega, by omega⟩, ?_⟩
      · intro e he
        rcases mem_union.1 he with he | he
        · exact hA (h.nl_iff.1 he).1
        · exact (mem_sdiff.1 (hs he)).1
      · intro e he
        by_cases h7 : r (insert e T) = r T
        · exact mem_union_right _ (mem_filter.2 ⟨hA he, h7⟩)
        · exact mem_union_left _ (mem_union_left _ (h.nl_iff.2 ⟨he, h7⟩))
    · intro X hX
      simp only [coe_filter, Set.mem_ofPred_eq] at hX
      have h1 := h.basis_inter hX.1 hX.2
      simp only [← h1]
      ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · intro Y hY
      simp only [mem_coe] at hY
      have hs := (mem_bs.1 hY).1
      ext e
      have h1 := h.nl_iff (T := T) (B := A) (e := e)
      have h2 := @hs e
      simp only [mem_union, mem_sdiff] at h2 ⊢; tauto
  · rw [ite_eq_right ht, zero_mul]
    symm
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X hX hAX
    apply ht
    have h1 := h.basis_inter hX hAX
    have h2 := h.indep_sub (mem_bs.1 hX).2.1 (inter_subset_left : X ∩ A ⊆ X)
    have h3 := h.rk_nl T A ∅
    simp only [union_empty] at h3
    unfold tv
    rw [← h3, ← h1, h2]

variable (r) in
/-- Alternating sum of genericity over all ordered set partitions of `S`. -/
def alt (T S : Finset α) : ℚ := ∑ L ∈ comps S, (-1) ^ L.length * G r T L

lemma alt_step (T S A : Finset α) :
    ∑ L ∈ comps (S \ A), (-1 : ℚ) ^ (A :: L).length * G r T (A :: L) =
      - ((if tv r T A then 1 else 0) * alt r (T ∪ A) (S \ A)) := by
  rw [alt, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [List.length_cons, G, pow_succ]; ring

lemma swap_sum (T S : Finset α) (𝒜 : Finset (Finset α)) :
    ∑ A ∈ 𝒜, (-1 : ℚ) ^ A.card * (((bs r T S).filter fun X => A ⊆ X ∪ lp r T S).card : ℚ) =
      ∑ X ∈ bs r T S, ∑ A ∈ 𝒜 with A ⊆ X ∪ lp r T S, (-1 : ℚ) ^ A.card := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => sum_congr rfl fun A _ => ?_
  split_ifs <;> simp

lemma sum_pow_neg_one (Z : Finset α) :
    ∑ A ∈ Z.powerset, (-1 : ℚ) ^ A.card = if Z = ∅ then 1 else 0 := by
  have := sum_powerset_neg_one_pow_card (x := Z)
  have h2 := congrArg (Int.cast : ℤ → ℚ) this
  push_cast at h2
  exact h2

lemma neg_pow_sdiff {A S : Finset α} (h : A ⊆ S) :
    (-1 : ℚ) ^ (S \ A).card = (-1) ^ S.card * (-1) ^ A.card := by
  rw [← card_sdiff_add_card_eq_card h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- All elements of `S` are loops when some basis together with the loops is empty. -/
lemma IsRk.no_empty (_h : IsRk r) {T S X : Finset α} (hS : S ≠ ∅) (hX : X ∈ bs r T S) :
    X ∪ lp r T S ≠ ∅ := by
  intro h0
  rw [union_eq_empty] at h0
  obtain ⟨rfl, h1⟩ := h0
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 hS
  have h2 := (mem_bs.1 hX).2.2
  have h3 := _h.mono T (insert e T) (subset_insert _ _)
  have h4 := _h.mono (insert e T) (T ∪ S) (by
    intro a; simp only [mem_insert, mem_union]; rintro (rfl | h) <;> simp [*])
  have : e ∈ lp r T S := mem_filter.2 ⟨he, by simp at h2; omega⟩
  rw [h1] at this; simp at this

lemma IsRk.alt_eq (h : IsRk r) (T S : Finset α) :
    alt r T S = (-1) ^ S.card * (bs r T S).card := by
  induction hn : S.card using Nat.strong_induction_on generalizing T S with
  | _ n ih =>
  subst hn
  by_cases hS : S = ∅
  · subst hS
    have : bs r T ∅ = {∅} := by
      ext X; rw [mem_bs, mem_singleton, subset_empty]
      constructor
      · exact fun h => h.1
      · rintro rfl; simp
    simp [alt, comps_empty, G, this]
  have key : ∀ A ∈ S.powerset.erase ∅,
      ∑ L ∈ comps (S \ A), (-1 : ℚ) ^ (A :: L).length * G r T (A :: L) =
      - (-1) ^ S.card * ((-1) ^ A.card *
        (((bs r T S).filter fun X => A ⊆ X ∪ lp r T S).card : ℚ)) := by
    intro A hA
    simp only [mem_erase, mem_powerset] at hA
    have hlt : (S \ A).card < S.card := by
      have h1 := card_sdiff_add_card_eq_card hA.2
      have h2 := card_pos.2 (nonempty_iff_ne_empty.2 hA.1)
      omega
    rw [alt_step, ih _ hlt (T ∪ A) (S \ A) rfl, neg_pow_sdiff hA.2, ← h.count hA.2]
    ring
  rw [alt, sum_comps hS, sum_congr rfl key, ← mul_sum, swap_sum,
    neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 1
  have hc : ((bs r T S).card : ℚ) = ∑ X ∈ bs r T S, (1 : ℚ) := by simp
  rw [hc]
  refine sum_congr rfl fun X hX => ?_
  have hne := h.no_empty hS hX
  have hsub : X ∪ lp r T S ⊆ S := union_subset (mem_bs.1 hX).1 (filter_subset _ _)
  have h1 : (S.powerset.erase ∅).filter (· ⊆ X ∪ lp r T S) = (X ∪ lp r T S).powerset.erase ∅ := by
    ext A; simp only [mem_filter, mem_erase, mem_powerset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hsub⟩, h.2⟩⟩
  rw [h1]
  have h2 := sum_pow_neg_one (X ∪ lp r T S)
  rw [ite_eq_right hne, ← add_sum_erase _ _ (empty_mem_powerset _)] at h2
  simp only [card_empty, pow_zero] at h2
  linarith

variable (r) in
/-- The part of `alt` in which the heaviest block contains `i`. -/
def altAt (T S : Finset α) (i : α) : ℚ :=
  ∑ L ∈ comps S, if i ∈ L.headD ∅ then (-1) ^ L.length * G r T L else 0

variable (r) in
/-- The minor on `S` after contraction of `T` is loopless of rank one. -/
def rk1 (T S : Finset α) : Prop := (∀ e ∈ S, r (insert e T) ≠ r T) ∧ r (T ∪ S) = r T + 1

instance (T B : Finset α) : Decidable (rk1 r T B) := by unfold rk1; infer_instance

lemma sum_pow_at (Z : Finset α) (i : α) :
    ∑ A ∈ Z.powerset with i ∈ A, (-1 : ℚ) ^ A.card = if Z = {i} then -1 else 0 := by
  by_cases hi : i ∈ Z
  · have h1 := sum_pow_neg_one (Z.erase i)
    have h2 : ∑ A ∈ Z.powerset with i ∈ A, (-1 : ℚ) ^ A.card
        = - ∑ A ∈ (Z.erase i).powerset, (-1 : ℚ) ^ A.card := by
      rw [← sum_neg_distrib]
      refine sum_nbij' (fun A => A.erase i) (fun A => insert i A) ?_ ?_ ?_ ?_ ?_
      · intro A hA; simp only [mem_filter, mem_powerset] at hA ⊢
        exact erase_subset_erase _ hA.1
      · intro A hA; simp only [mem_filter, mem_powerset] at hA ⊢
        exact ⟨insert_subset hi (hA.trans (erase_subset _ _)), mem_insert_self _ _⟩
      · intro A hA; exact insert_erase (mem_filter.1 hA).2
      · intro A hA; exact erase_insert fun h => by simpa using mem_powerset.1 hA h
      · intro A hA
        have := card_erase_add_one (mem_filter.1 hA).2
        rw [← this, pow_succ]; ring
    rw [h2, h1]
    by_cases hZ : Z = {i}
    · simp [hZ]
    · have : Z.erase i ≠ ∅ := by
        rw [Ne, erase_eq_empty_iff]; rintro (rfl | h)
        · simp at hi
        · exact hZ h
      simp [hZ, this]
  · have h1 : Z.powerset.filter (i ∈ ·) = ∅ := by
      rw [filter_eq_empty_iff]; intro A hA h; exact hi (mem_powerset.1 hA h)
    have : Z ≠ {i} := by rintro rfl; simp at hi
    simp [h1, this]

lemma IsRk.altAt_eq (h : IsRk r) (T S : Finset α) (hS : 2 ≤ S.card) {i : α} (hi : i ∈ S) :
    altAt r T S i = (-1) ^ S.card * (if rk1 r T S then 1 else 0) := by
  have hS0 : S ≠ ∅ := by rintro rfl; simp at hS
  have key : ∀ A ∈ S.powerset.erase ∅,
      (∑ L ∈ comps (S \ A), if i ∈ (A :: L).headD ∅ then
        (-1 : ℚ) ^ (A :: L).length * G r T (A :: L) else 0) =
      if i ∈ A then - (-1) ^ S.card * ((-1) ^ A.card *
        (((bs r T S).filter fun X => A ⊆ X ∪ lp r T S).card : ℚ)) else 0 := by
    intro A hA
    simp only [mem_erase, mem_powerset] at hA
    by_cases hiA : i ∈ A
    · rw [ite_eq_left hiA, sum_congr rfl fun L _ => ite_eq_left (by simpa using hiA), alt_step, h.alt_eq,
        neg_pow_sdiff hA.2, ← h.count hA.2]
      ring
    · rw [ite_eq_right hiA, sum_congr rfl fun L _ => ite_eq_right (by simpa using hiA), sum_const_zero]
  rw [altAt, sum_comps hS0, sum_congr rfl key, ← sum_filter, ← mul_sum, swap_sum, neg_mul,
    ← mul_neg, ← sum_neg_distrib]
  congr 1
  have h2 : ∀ X ∈ bs r T S, -(∑ A ∈ (S.powerset.erase ∅).filter (i ∈ ·) with A ⊆ X ∪ lp r T S,
      (-1 : ℚ) ^ A.card) = if X ∪ lp r T S = {i} then 1 else 0 := by
    intro X hX
    have hsub : X ∪ lp r T S ⊆ S := union_subset (mem_bs.1 hX).1 (filter_subset _ _)
    have h1 : ((S.powerset.erase ∅).filter (i ∈ ·)).filter (· ⊆ X ∪ lp r T S)
        = (X ∪ lp r T S).powerset.filter (i ∈ ·) := by
      ext A; simp only [mem_filter, mem_erase, mem_powerset]
      refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨?_, h.1.trans hsub⟩, h.2⟩, h.1⟩⟩
      rintro rfl; simp at h
    rw [h1, sum_pow_at]
    split_ifs <;> simp
  rw [sum_congr rfl h2]
  have h3 : ∀ X ∈ bs r T S, X ∪ lp r T S = {i} ↔ (rk1 r T S ∧ X = {i}) := by
    intro X hX
    obtain ⟨hs, h4, h5⟩ := mem_bs.1 hX
    constructor
    · intro hX1
      have hXi : X ⊆ {i} := hX1 ▸ subset_union_left
      have hLi : lp r T S ⊆ {i} := hX1 ▸ subset_union_right
      rcases subset_singleton_iff.1 hXi with rfl | rfl
      · exfalso
        have : S ⊆ {i} := by
          refine subset_trans ?_ hLi
          intro e he
          have h3 := h.mono T (insert e T) (subset_insert _ _)
          have h4 := h.mono (insert e T) (T ∪ S) (by
            intro a; simp only [mem_insert, mem_union]; rintro (rfl | h) <;> simp [*])
          exact mem_filter.2 ⟨he, by simp at h5; omega⟩
        have := card_le_card this
        simp at this; omega
      · refine ⟨⟨?_, by simpa using h5⟩, rfl⟩
        intro e he hl
        have h6 : e = i := by simpa using hLi (mem_filter.2 ⟨he, hl⟩)
        subst h6
        have := h.basis_nonloop h4 (mem_singleton_self e)
        omega
    · rintro ⟨h6, rfl⟩
      have : lp r T S = ∅ := by
        rw [lp, filter_eq_empty_iff]; intro e he; exact h6.1 e he
      simp [this]
  by_cases hr : rk1 r T S
  · rw [ite_eq_left hr]
    have hib : {i} ∈ bs r T S := by
      rw [mem_bs]
      refine ⟨by simpa using hi, ?_, by simpa using hr.2⟩
      have h1 := hr.1 i hi
      have h2 := h.ins i T
      have h3 := h.mono T (insert i T) (subset_insert _ _)
      rw [card_singleton, union_comm, singleton_union]; omega
    rw [sum_eq_single_of_mem _ hib]
    · rw [ite_eq_left ((h3 _ hib).2 ⟨hr, rfl⟩)]
    · intro X hX hne
      rw [ite_eq_right fun h => hne ((h3 X hX).1 h).2]
  · rw [ite_eq_right hr]
    refine sum_eq_zero fun X hX => ?_
    rw [ite_eq_right fun h => hr ((h3 X hX).1 h).1]

end RankFunctions


section Straightening

variable {d : ℕ}

lemma isComp_append {α : Type*} [DecidableEq α] {S : Finset α} {L M : List (Finset α)} :
    IsComp S (L ++ M) ↔ IsComp (un L) L ∧ IsComp (un M) M ∧ Disjoint (un L) (un M) ∧
      un L ∪ un M = S := by
  unfold IsComp
  rw [List.pairwise_append, un_append]
  have h : (∀ a ∈ L, ∀ b ∈ M, Disjoint a b) ↔ Disjoint (un L) (un M) := by
    rw [disjoint_comm, disjoint_un]
    refine forall₂_congr fun a _ => ?_
    rw [disjoint_comm, disjoint_un]
  rw [h]
  constructor
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    exact ⟨⟨fun B hB => h1 B (by simp [hB]), h2, rfl⟩, ⟨fun B hB => h1 B (by simp [hB]), h3, rfl⟩,
      h4, h5⟩
  · rintro ⟨⟨h1, h2, -⟩, ⟨h3, h4, -⟩, h5, h6⟩
    refine ⟨fun B hB => ?_, ⟨h2, h4, h5⟩, h6⟩
    rcases List.mem_append.1 hB with h | h
    · exact h1 B h
    · exact h3 B h

/-- Position of the largest element. -/
def mxv (B : Finset (Fin d)) : ℕ := B.sup fun x => x.val
/-- Reversed position of the smallest element. -/
def mnv (B : Finset (Fin d)) : ℕ := B.sup fun x => d - 1 - x.val
/-- Spread of a block, up to a constant. -/
def sp (B : Finset (Fin d)) : ℕ := mxv B + mnv B
/-- Sum of the spreads of the blocks. -/
def spl (L : List (Finset (Fin d))) : ℕ := (L.map sp).sum
/-- Sum of the largest elements weighted by position. -/
def psi : ℕ → List (Finset (Fin d)) → ℕ
  | _, [] => 0
  | n, B :: L => n * mxv B + psi (n + 1) L

lemma psi_append (n : ℕ) (L M : List (Finset (Fin d))) :
    psi n (L ++ M) = psi n L + psi (n + L.length) M := by
  induction L generalizing n with
  | nil => simp [psi]
  | cons B L ih => 
    have h : n + 1 + L.length = n + (L.length + 1) := by omega
    simp only [List.cons_append, psi, ih, List.length_cons, h, add_assoc]

lemma le_mxv {B : Finset (Fin d)} {x : Fin d} (h : x ∈ B) : x.val ≤ mxv B :=
  le_sup (f := fun x : Fin d => x.val) h
lemma le_mnv {B : Finset (Fin d)} {x : Fin d} (h : x ∈ B) : d - 1 - x.val ≤ mnv B :=
  le_sup (f := fun x : Fin d => d - 1 - x.val) h
lemma exists_mxv {B : Finset (Fin d)} (h : B.Nonempty) : ∃ x ∈ B, mxv B = x.val :=
  exists_mem_eq_sup B h _
lemma exists_mnv {B : Finset (Fin d)} (h : B.Nonempty) : ∃ x ∈ B, mnv B = d - 1 - x.val :=
  exists_mem_eq_sup B h _

/-- Splitting `X ∪ Y` (all of `X` above all of `Y`) in another way that separates `min X` from
`max Y` increases the total spread, unless it is the same splitting. -/
lemma two_blocks {X Y A C : Finset (Fin d)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, y < x) (hu : A ∪ C = X ∪ Y)
    {i j : Fin d} (hi : i ∈ X) (hi' : ∀ x ∈ X, i ≤ x) (hj : j ∈ Y) (hj' : ∀ y ∈ Y, y ≤ j)
    (hiA : i ∈ A) (hjA : j ∈ C) :
    sp X + sp Y < sp A + sp C ∨ (A = X ∧ C = Y) := by
  classical
  by_cases hc : ∃ a ∈ A, ∃ c ∈ C, a ≤ c
  · left
    obtain ⟨a, ha, c, hc, hac⟩ := hc
    obtain ⟨M, hM, hM'⟩ := exists_mxv hX
    obtain ⟨m, hm, hm'⟩ := exists_mnv hY
    obtain ⟨n, hn, hn'⟩ := exists_mnv hX
    obtain ⟨k, hk, hk'⟩ := exists_mxv hY
    have h1 := hXY n hn k hk
    have hMM : M ∈ A ∪ C := by rw [hu]; simp [hM]
    have hmm : m ∈ A ∪ C := by rw [hu]; simp [hm]
    have a1 := le_mxv ha
    have a2 := le_mnv ha
    have c1 := le_mxv hc
    have c2 := le_mnv hc
    have a3 := le_mxv hiA
    have c3 := le_mnv hjA
    have hij : j.val < i.val := hXY i hi j hj
    have l4 := i.isLt
    have hacv : a.val ≤ c.val := hac
    have h1v : k.val < n.val := h1
    have l1 := a.isLt
    have l2 := c.isLt
    have l3 := n.isLt
    unfold sp
    rcases mem_union.1 hMM with h2 | h2 <;> rcases mem_union.1 hmm with h3 | h3 <;>
      have e1 := le_mxv h2 <;> have e2 := le_mnv h3 <;> omega
  · right
    push Not at hc
    have hAX : ∀ x ∈ X, x ∈ A := by
      intro x hx
      by_contra hxA
      have : x ∈ A ∪ C := by rw [hu]; simp [hx]
      have h1 := hc i hiA x ((mem_union.1 this).resolve_left hxA)
      exact absurd (hi' x hx) (not_le.2 h1)
    have hCY : ∀ y ∈ Y, y ∈ C := by
      intro y hy
      by_contra hyC
      have : y ∈ A ∪ C := by rw [hu]; simp [hy]
      have h1 := hc y ((mem_union.1 this).resolve_right hyC) j hjA
      exact absurd (hj' y hy) (not_le.2 h1)
    constructor
    · refine Subset.antisymm (fun a ha => ?_) hAX
      have : a ∈ X ∪ Y := by rw [← hu]; simp [ha]
      refine (mem_union.1 this).resolve_right fun h => ?_
      exact lt_irrefl _ (hc a ha a (hCY a h))
    · refine Subset.antisymm (fun a ha => ?_) hCY
      have : a ∈ X ∪ Y := by rw [← hu]; simp [ha]
      refine (mem_union.1 this).resolve_left fun h => ?_
      exact lt_irrefl _ (hc a (hAX a h) a ha)

/-- The max-min condition for a list of blocks written with the heaviest block first. -/
def MM (L : List (Finset (Fin d))) : Prop :=
  L.IsChain fun X Y => ∃ x ∈ X, ∃ y ∈ Y, x < y

/-- The key that increases in the straightening. -/
def key (L : List (Finset (Fin d))) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (L.length, toLex (spl L, psi 0 L))

lemma key_lt {L M : List (Finset (Fin d))} : key L < key M ↔ L.length < M.length ∨
    L.length = M.length ∧ (spl L < spl M ∨ spl L = spl M ∧ psi 0 L < psi 0 M) := by
  simp [key, Prod.Lex.toLex_lt_toLex]

variable {ι : Type*} [Fintype ι] {R : ι → Finset (Fin d) → ℕ}

/-- Coefficient of the relation. -/
def cf (i j : Fin d) (τ : List (Finset (Fin d))) : ℚ :=
  (if i ∈ τ.headD ∅ then (-1) ^ τ.length else 0) - (if j ∈ τ.headD ∅ then (-1) ^ τ.length else 0)

lemma relation (hR : ∀ t, IsRk (R t)) (a : ι → ℚ) (P Q : List (Finset (Fin d)))
    (S : Finset (Fin d)) (hS : 2 ≤ S.card) {i j : Fin d} (hi : i ∈ S) (hj : j ∈ S) :
    ∑ τ ∈ comps S, cf i j τ * ∑ t, a t * G (R t) ∅ (P ++ (τ ++ Q)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have h1 : ∀ τ ∈ comps S, cf i j τ * (a t * G (R t) ∅ (P ++ (τ ++ Q))) =
      (a t * G (R t) ∅ P * G (R t) (un P ∪ S) Q) *
      ((if i ∈ τ.headD ∅ then (-1) ^ τ.length * G (R t) (un P) τ else 0) -
        (if j ∈ τ.headD ∅ then (-1) ^ τ.length * G (R t) (un P) τ else 0)) := by
    intro τ hτ
    rw [G_append, G_append, empty_union, (mem_comps.1 hτ).2.2, cf]
    split_ifs <;> ring
  rw [sum_congr rfl h1, ← mul_sum, sum_sub_distrib]
  have h2 := (hR t).altAt_eq (un P) S hS hi
  have h3 := (hR t).altAt_eq (un P) S hS hj
  rw [altAt] at h2 h3
  rw [h2, h3, sub_self, mul_zero]

theorem straighten (hR : ∀ t, IsRk (R t)) (a : ι → ℚ) (S : Finset (Fin d))
    (h : ∀ L ∈ comps S, MM L → ∑ t, a t * G (R t) ∅ L = 0) :
    ∀ L ∈ comps S, ∑ t, a t * G (R t) ∅ L = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨L0, hL0, hL0'⟩ := hcon
  obtain ⟨L, hL, hmax⟩ := exists_max_image
    ((comps S).filter fun L => ∑ t, a t * G (R t) ∅ L ≠ 0) key ⟨L0, mem_filter.2 ⟨hL0, hL0'⟩⟩
  obtain ⟨hLS, hLne⟩ := mem_filter.1 hL
  have hnot : ¬ MM L := fun hm => hLne (h L hLS hm)
  rw [MM, List.isChain_iff_forall_rel_of_append_cons_cons] at hnot
  push Not at hnot
  obtain ⟨X, Y, P, Q, rfl, hXY⟩ := hnot
  have hL1 : P ++ X :: Y :: Q = P ++ ([X, Y] ++ Q) := rfl
  rw [hL1] at hLS hLne hmax
  have hc := mem_comps.1 hLS
  obtain ⟨hcP, hcR, hd1, hu1⟩ := isComp_append.1 hc
  obtain ⟨hcXY, hcQ, hd2, hu2⟩ := isComp_append.1 hcR
  have hX : X.Nonempty := hcXY.1 X (by simp)
  have hY : Y.Nonempty := hcXY.1 Y (by simp)
  have hdis : Disjoint X Y := by simpa using hcXY.2.1
  have hlt : ∀ x ∈ X, ∀ y ∈ Y, y < x := fun x hx y hy =>
    lt_of_le_of_ne (hXY x hx y hy) fun hh => disjoint_left.1 hdis hx (hh ▸ hy)
  have hunXY : un [X, Y] = X ∪ Y := by simp
  have hi := min'_mem X hX
  have hi' : ∀ x ∈ X, X.min' hX ≤ x := fun x hx => min'_le X x hx
  have hj := max'_mem Y hY
  have hj' : ∀ y ∈ Y, y ≤ Y.max' hY := fun y hy => le_max' Y y hy
  set i := X.min' hX
  set j := Y.max' hY
  have hij := hlt i hi j hj
  have hcard : 2 ≤ (X ∪ Y).card := by
    rw [card_union_of_disjoint hdis]
    have := card_pos.2 hX; have := card_pos.2 hY; omega
  have hrel := relation hR a P Q (X ∪ Y) hcard (i := i) (j := j) (by simp [hi]) (by simp [hj])
  have hmem : [X, Y] ∈ comps (X ∪ Y) := by rw [mem_comps, ← hunXY]; exact hcXY
  rw [sum_eq_single_of_mem _ hmem] at hrel
  · have hjX : j ∉ X := fun hh => lt_irrefl _ (hlt j hh j hj)
    have : cf i j [X, Y] = 1 := by simp [cf, hi, hjX]
    rw [this, one_mul] at hrel
    exact hLne hrel
  · intro τ hτ hne
    by_cases hcf : cf i j τ = 0
    · rw [hcf, zero_mul]
    have hτc := mem_comps.1 hτ
    have hunτ : un τ = X ∪ Y := hτc.2.2
    have hnew : P ++ (τ ++ Q) ∈ comps S := by
      rw [mem_comps, isComp_append, isComp_append, un_append, hunτ]
      rw [un_append, hunXY] at hd1 hu1
      rw [hunXY] at hd2
      exact ⟨hcP, ⟨hτc, hcQ, hd2, rfl⟩, hd1, hu1⟩
    have hgt : key (P ++ ([X, Y] ++ Q)) < key (P ++ (τ ++ Q)) := by
      rw [key_lt]
      match τ, hτc, hunτ, hcf, hne with
      | [], _, hunτ, _, _ =>
        exfalso
        have : i ∈ X ∪ Y := by simp [hi]
        rw [← hunτ] at this; simp at this
      | [A], _, hunτ, hcf, _ =>
        exfalso
        have hA : A = X ∪ Y := by simpa using hunτ
        apply hcf
        simp [cf, hA, hi, hj]
      | [A, C], hτc, hunτ, hcf, hne =>
        right
        refine ⟨by simp, ?_⟩
        have hAC : A ∪ C = X ∪ Y := by simpa using hunτ
        have hiAC : i ∈ A ∪ C := by rw [hAC]; simp [hi]
        have hjAC : j ∈ A ∪ C := by rw [hAC]; simp [hj]
        by_cases hiA : i ∈ A
        · have hjA : j ∉ A := by
            intro hjA; apply hcf; simp [cf, hiA, hjA]
          rcases two_blocks hX hY hlt hAC hi hi' hj hj' hiA
            ((mem_union.1 hjAC).resolve_left hjA) with h1 | ⟨rfl, rfl⟩
          · left; simp only [spl, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]; omega
          · exact absurd rfl hne
        · have hjA : j ∈ A := by
            by_contra hjA; apply hcf; simp [cf, hiA, hjA]
          rcases two_blocks hX hY hlt (by rw [union_comm]; exact hAC) hi hi' hj hj'
            ((mem_union.1 hiAC).resolve_left hiA) hjA with h1 | ⟨rfl, rfl⟩
          · left; simp only [spl, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil]; omega
          · right
            constructor
            · simp only [spl, List.map_append, List.sum_append, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]; omega
            · obtain ⟨x, hx, hx'⟩ := exists_mxv hX
              obtain ⟨y, hy, hy'⟩ := exists_mxv hY
              have h2 : y.val < x.val := hlt x hx y hy
              simp only [psi_append, psi, List.length_cons, List.length_nil]
              rw [hx', hy']
              nlinarith
      | A :: B :: C :: τ', _, _, _, _ =>
        left; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have : ∑ t, a t * G (R t) ∅ (P ++ (τ ++ Q)) = 0 := by
      by_contra hne'
      exact absurd (hmax _ (mem_filter.2 ⟨hnew, hne'⟩)) (not_le.2 hgt)
    rw [this, mul_zero]

end Straightening

section FlatChains

variable {α : Type*} [DecidableEq α] {r : Finset α → ℕ}

variable (r) in
/-- Detector words: every step is a singleton or a loopless minor of rank one. -/
def PW : Finset α → List (Finset α) → ℚ
  | _, [] => 1
  | T, B :: L => (if B.card = 1 ∨ rk1 r T B then 1 else 0) * PW (T ∪ B) L

variable (r) in
/-- Chain-of-flats words: every step is a loopless minor of rank one. -/
def QW : Finset α → List (Finset α) → ℚ
  | _, [] => 1
  | T, B :: L => (if rk1 r T B then 1 else 0) * QW (T ∪ B) L

lemma IsRk.tv_single (h : IsRk r) (T : Finset α) (i : α) : tv r T {i} := by
  unfold tv
  have h1 := h.mono T (insert i T) (subset_insert _ _)
  have h2 := h.ins i T
  rw [union_comm, singleton_union]
  by_cases h3 : r (insert i T) = r T
  · have : nl r T {i} = ∅ := by
      ext e; rw [h.nl_iff]; simp only [mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, h4⟩; exact h4 h3
    rw [this]; simp [h3]
  · have : nl r T {i} = {i} := by
      ext e; rw [h.nl_iff]; simp only [mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, h3⟩
    rw [this, card_singleton]; omega

lemma IsRk.detector (h : IsRk r) (T B : Finset α) {b : α} (hb : b ∈ B) :
    (if B.card = 1 ∨ rk1 r T B then (1 : ℚ) else 0) = (-1) ^ B.card * altAt r T B b := by
  by_cases h1 : B.card = 1
  · obtain ⟨c, rfl⟩ := card_eq_one.1 h1
    obtain rfl : b = c := by simpa using hb
    have h2 : (({b} : Finset α).powerset.erase ∅) = {{b}} := by
      ext A; simp only [mem_erase, mem_powerset, subset_singleton_iff, mem_singleton]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro rfl; exact ⟨singleton_ne_empty _, Or.inr rfl⟩
    rw [altAt, sum_comps (singleton_ne_empty b), h2, sum_singleton, Finset.sdiff_self, comps_empty,
      sum_singleton]
    simp [G, h.tv_single T b]
  · have h2 : 2 ≤ B.card := by have := card_pos.2 ⟨b, hb⟩; omega
    rw [h.altAt_eq T B h2 hb, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp [h1]

variable {ι : Type*} [Fintype ι] {R : ι → Finset α → ℕ}

lemma toPW (hR : ∀ t, IsRk (R t)) (a : ι → ℚ) (S : Finset α)
    (h : ∀ L ∈ comps S, ∑ t, a t * G (R t) ∅ L = 0) (L : List (Finset α)) :
    ∀ P : List (Finset α), IsComp S (P ++ L) →
      ∑ t, a t * (G (R t) ∅ P * PW (R t) (un P) L) = 0 := by
  induction L with
  | nil =>
    intro P hP
    simpa [PW] using h P (mem_comps.2 (by simpa using hP))
  | cons B L ih =>
    intro P hP
    obtain ⟨hcP, hcR, hd1, hu1⟩ := isComp_append.1 hP
    have hBL : B :: L = [B] ++ L := rfl
    rw [hBL] at hcR hd1 hu1
    obtain ⟨hcB, hcL, hd2, hu2⟩ := isComp_append.1 hcR
    have hB : un [B] = B := by simp
    obtain ⟨b, hb⟩ := hcB.1 B (by simp)
    have h1 : ∀ t, a t * (G (R t) ∅ P * PW (R t) (un P) (B :: L)) =
        ∑ τ ∈ comps B, (if b ∈ τ.headD ∅ then (-1) ^ B.card * (-1) ^ τ.length else 0) *
          (a t * (G (R t) ∅ (P ++ τ) * PW (R t) (un (P ++ τ)) L)) := by
      intro t
      rw [PW, (hR t).detector (un P) B hb, altAt]
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun τ hτ => ?_
      rw [G_append, un_append, (mem_comps.1 hτ).2.2, empty_union]
      split_ifs <;> ring
    simp_rw [h1]
    rw [sum_comm]
    refine sum_eq_zero fun τ hτ => ?_
    rw [← mul_sum, ih (P ++ τ), mul_zero]
    have hτc := mem_comps.1 hτ
    rw [List.append_assoc, isComp_append, isComp_append, un_append, hτc.2.2]
    rw [un_append, hB] at hd1 hu1
    rw [hB] at hd2
    exact ⟨hcP, ⟨hτc, hcL, hd2, rfl⟩, hd1, hu1⟩

lemma IsRk.pw_rank (h : IsRk r) (L : List (Finset α)) : ∀ T, PW r T L ≠ 0 →
    r (T ∪ un L) ≤ r T + L.length ∧ (r (T ∪ un L) = r T + L.length → PW r T L = QW r T L) := by
  induction L with
  | nil => intro T _; simp [PW, QW]
  | cons B L ih =>
    intro T hT
    rw [PW] at hT
    have h1 := ih (T ∪ B) (right_ne_zero_of_mul hT)
    have h2 : B.card = 1 ∨ rk1 r T B := by
      by_contra hh; rw [ite_eq_right hh, zero_mul] at hT; exact hT rfl
    have h3 : r (T ∪ B) ≤ r T + 1 := by
      rcases h2 with h2 | h2
      · have := h.union_le T B; omega
      · exact h2.2.le
    rw [un_cons, ← union_assoc, List.length_cons]
    refine ⟨by omega, fun h4 => ?_⟩
    have h5 : r (T ∪ B) = r T + 1 := by omega
    have h6 : rk1 r T B := by
      rcases h2 with h2 | h2
      · obtain ⟨c, rfl⟩ := card_eq_one.1 h2
        refine ⟨fun e he => ?_, h5⟩
        obtain rfl : e = c := by simpa using he
        rw [union_comm, singleton_union] at h5; omega
      · exact h2
    rw [PW, QW, ite_eq_left h2, ite_eq_left h6, h1.2 (by omega)]

lemma IsRk.qw_rank (h : IsRk r) (L : List (Finset α)) : ∀ T, QW r T L ≠ 0 →
    r (T ∪ un L) = r T + L.length := by
  induction L with
  | nil => intro T _; simp
  | cons B L ih =>
    intro T hT
    rw [QW] at hT
    have h1 := ih (T ∪ B) (right_ne_zero_of_mul hT)
    have h2 : rk1 r T B := by
      by_contra hh; rw [ite_eq_right hh, zero_mul] at hT; exact hT rfl
    have := h2.2
    rw [un_cons, ← union_assoc, List.length_cons]; omega

lemma toQW (hR : ∀ t, IsRk (R t)) (a : ι → ℚ) (S : Finset α)
    (h : ∀ L ∈ comps S, ∑ t, a t * PW (R t) ∅ L = 0) (n : ℕ)
    (hn : ∀ t, R t S < n → a t = 0) :
    ∀ L ∈ comps S, ∑ t, (if R t S = n then a t else 0) * QW (R t) ∅ L = 0 := by
  intro L hL
  have hu := (mem_comps.1 hL).2.2
  by_cases hl : L.length = n
  · refine Eq.trans ?_ (h L hL)
    refine sum_congr rfl fun t _ => ?_
    by_cases hP : PW (R t) ∅ L = 0
    · rw [hP, mul_zero]
      split_ifs with h1
      · by_cases hQ : QW (R t) ∅ L = 0
        · rw [hQ, mul_zero]
        · exfalso
          -- a nonzero chain word is a nonzero detector word
          have : ∀ (M : List (Finset α)) (T : Finset α), QW (R t) T M ≠ 0 → PW (R t) T M ≠ 0 := by
            intro M
            induction M with
            | nil => intro T _; simp [PW]
            | cons B M ih =>
              intro T hT
              rw [QW] at hT
              have h2 : rk1 (R t) T B := by
                by_contra hh; rw [ite_eq_right hh, zero_mul] at hT; exact hT rfl
              rw [PW, ite_eq_left (Or.inr h2), one_mul]
              exact ih _ (right_ne_zero_of_mul hT)
          exact this L ∅ hQ hP
      · rw [zero_mul]
    · have h1 := (hR t).pw_rank L ∅ hP
      rw [empty_union, hu, (hR t).empty, zero_add] at h1
      by_cases h2 : R t S = n
      · rw [ite_eq_left h2, h1.2 (by omega)]
      · rw [ite_eq_right h2, hn t (by omega), zero_mul, zero_mul]
  · refine sum_eq_zero fun t _ => ?_
    split_ifs with h1
    · by_cases hQ : QW (R t) ∅ L = 0
      · rw [hQ, mul_zero]
      · have := (hR t).qw_rank L ∅ hQ
        rw [empty_union, hu, (hR t).empty] at this; omega
    · rw [zero_mul]

/-- If no nontrivial combination is killed by all chain words, then none is killed by all
genericity words. -/
theorem from_chains (hR : ∀ t, IsRk (R t)) (a : ι → ℚ) (S : Finset α)
    (hind : ∀ b : ι → ℚ, (∀ L ∈ comps S, ∑ t, b t * QW (R t) ∅ L = 0) → ∀ t, b t = 0)
    (h : ∀ L ∈ comps S, ∑ t, a t * G (R t) ∅ L = 0) : ∀ t, a t = 0 := by
  have hP : ∀ L ∈ comps S, ∑ t, a t * PW (R t) ∅ L = 0 := by
    intro L hL
    simpa [G] using toPW hR a S h L [] (by simpa using mem_comps.1 hL)
  have key : ∀ n t, R t S = n → a t = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t ht
      have := hind _ (toQW hR a S hP n fun s hs => ih _ hs s rfl) t
      simpa [ht] using this
  exact fun t => key _ t rfl

end FlatChains

end Swarm
