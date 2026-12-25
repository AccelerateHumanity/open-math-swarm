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

lemma IsRk.qw_rank (_h : IsRk r) (L : List (Finset α)) : ∀ T, QW r T L ≠ 0 →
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

/-- A flat of a matroid is cyclic if it is a union of circuits. -/
def IsCyclicFlat {α : Type*} (M : Matroid α) (F : Set α) : Prop :=
  M.IsFlat F ∧ ∀ e ∈ F, ∃ C ⊆ F, M.IsCircuit C ∧ e ∈ C

/-- A matroid is nested if its cyclic flats form a chain under inclusion. -/
def IsNested {α : Type*} (M : Matroid α) : Prop :=
  ∀ F G : Set α, IsCyclicFlat M F → IsCyclicFlat M G → F ⊆ G ∨ G ⊆ F

section Family

variable {α : Type*} [DecidableEq α]

/-- The rank function of a matroid on finite sets, with natural number values. -/
noncomputable def rkf (N : Matroid α) (X : Finset α) : ℕ := (N.eRk (X : Set α)).toNat

omit [DecidableEq α] in
lemma coe_rkf (N : Matroid α) (X : Finset α) : (rkf N X : ℕ∞) = N.eRk (X : Set α) := by
  apply ENat.natCast_toNat
  have := N.eRk_le_encard (X : Set α)
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) this

lemma isRk_rkf (N : Matroid α) : IsRk (rkf N) where
  empty := by simp [rkf]
  mono X Y h := by
    have := N.eRk_mono (coe_subset.2 h)
    rw [← coe_rkf, ← coe_rkf] at this; exact_mod_cast this
  ins e X := by
    have := N.eRk_insert_le_add_one e (X : Set α)
    rw [← coe_insert, ← coe_rkf, ← coe_rkf] at this; exact_mod_cast this
  sub X Y := by
    have := N.eRk_inter_add_eRk_union_le (X : Set α) Y
    rw [← coe_inter, ← coe_union, ← coe_rkf, ← coe_rkf, ← coe_rkf, ← coe_rkf] at this
    have h2 : rkf N (X ∩ Y) + rkf N (X ∪ Y) ≤ rkf N X + rkf N Y := by exact_mod_cast this
    omega

lemma IsRk.le_card {r : Finset α → ℕ} (h : IsRk r) (X : Finset α) : r X ≤ X.card := by
  have := h.union_le ∅ X
  rwa [empty_union, h.empty, zero_add] at this

omit [DecidableEq α] in
lemma indep_iff_rkf (N : Matroid α) (I : Finset α) : N.Indep I ↔ rkf N I = I.card := by
  rw [N.indep_iff_eRk_eq_encard_of_finite I.finite_toSet, ← coe_rkf,
    Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Iff.rfl

lemma rkf_eq (N : Matroid α) (X : Finset α) (n : ℕ)
    (h1 : ∃ I ⊆ X, N.Indep (I : Set α) ∧ I.card = n)
    (h2 : ∀ I ⊆ X, N.Indep (I : Set α) → I.card ≤ n) : rkf N X = n := by
  apply le_antisymm
  · have : N.eRk (X : Set α) ≤ n := by
      rw [N.eRk_le_iff]
      intro I hI hi
      obtain ⟨J, rfl⟩ := (X.finite_toSet.subset hI).exists_finset_coe
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast h2 J (by exact_mod_cast hI) hi
    rw [← coe_rkf] at this; exact_mod_cast this
  · obtain ⟨I, hI, hi, rfl⟩ := h1
    rw [← (indep_iff_rkf N I).1 hi]
    exact (isRk_rkf N).mono _ _ hI

/-- Rank condition satisfied by cyclic flats. -/
def CF (r : Finset α → ℕ) (E F : Finset α) : Prop :=
  F ⊆ E ∧ (∀ e ∈ E, e ∉ F → r (insert e F) ≠ r F) ∧ ∀ e ∈ F, r (F.erase e) = r F

lemma cf_of_cyclicFlat (N : Matroid α) (E F : Finset α) (hE : N.E = E)
    (h : IsCyclicFlat N (F : Set α)) : CF (rkf N) E F := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by have := h1.subset_ground; rw [hE] at this; exact_mod_cast this, ?_, ?_⟩
  · intro e he heF h3
    have h4 := N.eRk_insert_eq_add_one (e := e) (X := (F : Set α))
      ⟨by rw [hE]; exact_mod_cast he, by rw [h1.closure]; exact_mod_cast heF⟩
    rw [← coe_insert, ← coe_rkf, ← coe_rkf] at h4
    have : rkf N (insert e F) = rkf N F + 1 := by exact_mod_cast h4
    omega
  · intro e he
    obtain ⟨C, hCF, hC, heC⟩ := h2 e (by exact_mod_cast he)
    have h3 := hC.mem_closure_sdiff_singleton_of_mem heC
    have h4 : e ∈ N.closure ((F.erase e : Finset α) : Set α) := by
      refine N.closure_subset_closure ?_ h3
      rw [coe_erase]; exact Set.sdiff_subset_sdiff_left hCF
    have h5 := N.eRk_insert_closure_eq e ((F.erase e : Finset α) : Set α)
    rw [Set.insert_eq_of_mem h4, N.eRk_closure_eq, ← coe_insert, insert_erase he, ← coe_rkf,
      ← coe_rkf] at h5
    exact_mod_cast h5

/-- Nestedness in terms of the rank function. -/
def NestR (r : Finset α → ℕ) (E : Finset α) : Prop :=
  ∀ F G, CF r E F → CF r E G → F ⊆ G ∨ G ⊆ F

lemma nested_of_nestR (N : Matroid α) (E : Finset α) (hE : N.E = E) (h : NestR (rkf N) E) :
    IsNested N := by
  intro F G hF hG
  obtain ⟨F, rfl⟩ := (E.finite_toSet.subset (hE ▸ hF.1.subset_ground)).exists_finset_coe
  obtain ⟨G, rfl⟩ := (E.finite_toSet.subset (hE ▸ hG.1.subset_ground)).exists_finset_coe
  have := h F G (cf_of_cyclicFlat N E F hE hF) (cf_of_cyclicFlat N E G hE hG)
  exact_mod_cast this

/-- The nested matroid on `E` in which `D` is a cyclic flat of rank `k`, uniform on `D`, and
whose contraction by `D` has rank function `r`. -/
noncomputable def ext (E D : Finset α) (k : ℕ) (r : Finset α → ℕ) (hr : IsRk r) : Matroid α :=
  (IndepMatroid.ofFinset (E : Set α) (fun I => I ⊆ E ∧ I.card ≤ k + r (I \ D))
    (by simp)
    (by
      rintro I J ⟨h1, h2⟩ hIJ
      refine ⟨hIJ.trans h1, ?_⟩
      have h3 := hr.union_le (I \ D) ((J \ D) \ (I \ D))
      rw [union_sdiff_of_subset (sdiff_subset_sdiff hIJ subset_rfl)] at h3
      have h4 : ((J \ D) \ (I \ D)).card ≤ (J \ I).card := card_le_card (by
        intro x; simp only [mem_sdiff]; tauto)
      have h5 := card_sdiff_add_card_eq_card hIJ
      omega)
    (by
      rintro I J ⟨h1, h2⟩ ⟨h3, h4⟩ hlt
      by_cases h5 : I.card < k + r (I \ D)
      · obtain ⟨e, heJ, heI⟩ := exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e, heJ, heI, insert_subset (h3 heJ) h1, ?_⟩
        rw [card_insert_of_notMem heI]
        have := hr.mono (I \ D) (insert e I \ D) (sdiff_subset_sdiff (subset_insert _ _) subset_rfl)
        omega
      · have h6 : ∃ e ∈ J \ D, r (insert e (I \ D)) ≠ r (I \ D) := by
          by_contra hcon
          push Not at hcon
          have h7 := hr.clos (I \ D) (J \ D) hcon
          have h8 := hr.mono (J \ D) (I \ D ∪ J \ D) subset_union_right
          omega
        obtain ⟨e, he, hne⟩ := h6
        obtain ⟨heJ, heD⟩ := mem_sdiff.1 he
        have heI : e ∉ I := by
          intro hh; apply hne; rw [insert_eq_self.2]; exact mem_sdiff.2 ⟨hh, heD⟩
        refine ⟨e, heJ, heI, insert_subset (h3 heJ) h1, ?_⟩
        rw [card_insert_of_notMem heI, insert_sdiff_of_notMem _ heD]
        have := hr.mono (I \ D) (insert e (I \ D)) (subset_insert _ _)
        omega)
    (by rintro I ⟨h1, -⟩; exact_mod_cast h1)).matroid

lemma ext_E (E D : Finset α) (k : ℕ) (r : Finset α → ℕ) (hr : IsRk r) :
    (ext E D k r hr).E = E := rfl

lemma ext_indep {E D : Finset α} {k : ℕ} {r : Finset α → ℕ} {hr : IsRk r} {I : Finset α} :
    (ext E D k r hr).Indep I ↔ I ⊆ E ∧ I.card ≤ k + r (I \ D) := by
  unfold ext
  simp only [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep]

lemma ext_rk {E D : Finset α} {k : ℕ} {r : Finset α → ℕ} {hr : IsRk r} {X : Finset α}
    (hX : X ⊆ E) : rkf (ext E D k r hr) X = min X.card (k + r (X \ D)) := by
  apply rkf_eq
  · obtain ⟨I, hI, hmax⟩ := exists_max_image
      (X.powerset.filter fun I => I.card ≤ k + r (I \ D)) card ⟨∅, by simp⟩
    simp only [mem_filter, mem_powerset] at hI hmax
    refine ⟨I, hI.1, ext_indep.2 ⟨hI.1.trans hX, hI.2⟩, ?_⟩
    by_cases hIX : I = X
    · subst hIX; omega
    · have hbad : ∀ e ∈ X, e ∉ I → k + r (insert e I \ D) < I.card + 1 := by
        intro e he heI
        by_contra hcon
        have := hmax (insert e I) ⟨insert_subset he hI.1, by
          rw [card_insert_of_notMem heI]; omega⟩
        rw [card_insert_of_notMem heI] at this; omega
      obtain ⟨e, he, heI⟩ : ∃ e ∈ X, e ∉ I := by
        by_contra hcon; push Not at hcon; exact hIX (Subset.antisymm hI.1 hcon)
      have h1 := hbad e he heI
      have h2 := hr.mono (I \ D) (insert e I \ D) (sdiff_subset_sdiff (subset_insert _ _) subset_rfl)
      have h3 : r (I \ D ∪ X \ D) = r (I \ D) := by
        apply hr.clos
        intro x hx
        obtain ⟨hx, hxD⟩ := mem_sdiff.1 hx
        by_cases hxI : x ∈ I
        · rw [insert_eq_self.2]; exact mem_sdiff.2 ⟨hxI, hxD⟩
        · have h4 := hbad x hx hxI
          have h5 := hr.mono (I \ D) (insert x I \ D)
            (sdiff_subset_sdiff (subset_insert _ _) subset_rfl)
          rw [insert_sdiff_of_notMem _ hxD] at h4 h5
          omega
      rw [union_eq_right.2 (sdiff_subset_sdiff hI.1 subset_rfl)] at h3
      have h6 := card_le_card hI.1
      omega
  · intro I hI hi
    have h1 := (ext_indep.1 hi).2
    have h2 := card_le_card hI
    have h3 := hr.mono (I \ D) (X \ D) (sdiff_subset_sdiff hI subset_rfl)
    omega

omit [DecidableEq α] in
lemma loopless_of_rkf (N : Matroid α) (E : Finset α) (hE : N.E = E)
    (h : ∀ e ∈ E, rkf N {e} = 1) : N.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e he
  rw [← Matroid.eRk_singleton_eq_one_iff, ← coe_singleton, ← coe_rkf, h e (by
    rw [hE] at he; exact_mod_cast he)]
  rfl

lemma ext_cf {E D : Finset α} {k : ℕ} {r : Finset α → ℕ} {hr : IsRk r} (hD : D ⊆ E)
    {F : Finset α} (hF : CF (rkf (ext E D k r hr)) E F) :
    F = ∅ ∨ (D ⊆ F ∧ CF r (E \ D) (F \ D)) := by
  obtain ⟨h1, h2, h3⟩ := hF
  by_cases h0 : F = ∅
  · exact Or.inl h0
  right
  have hins : ∀ e ∈ E, insert e F ⊆ E := fun e he => insert_subset he h1
  have her : ∀ e, F.erase e ⊆ E := fun e => (erase_subset _ _).trans h1
  obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.2 h0
  have h4 := h3 e0 he0
  rw [ext_rk h1, ext_rk (her e0)] at h4
  have h5 := card_erase_add_one he0
  have h6 : k + r (F \ D) < F.card := by omega
  refine ⟨?_, sdiff_subset_sdiff h1 subset_rfl, ?_, ?_⟩
  · intro e he
    by_contra heF
    apply h2 e (hD he) heF
    rw [ext_rk h1, ext_rk (hins e (hD he)), insert_sdiff_of_mem _ he, card_insert_of_notMem heF]
    omega
  · intro e he heF hr'
    obtain ⟨heE, heD⟩ := mem_sdiff.1 he
    have heF' : e ∉ F := fun h => heF (mem_sdiff.2 ⟨h, heD⟩)
    apply h2 e heE heF'
    rw [ext_rk h1, ext_rk (hins e heE), insert_sdiff_of_notMem _ heD, card_insert_of_notMem heF',
      hr']
    omega
  · intro e he
    obtain ⟨heF, heD⟩ := mem_sdiff.1 he
    have h7 := h3 e heF
    have h8 := card_erase_add_one heF
    have h9 : F.erase e \ D = (F \ D).erase e := by
      ext x; simp only [mem_sdiff, mem_erase]; tauto
    have h10 := hr.mono _ _ (erase_subset e (F \ D))
    rw [ext_rk h1, ext_rk (her e), h9] at h7
    omega

lemma ext_nestR {E D : Finset α} {k : ℕ} {r : Finset α → ℕ} {hr : IsRk r} (hD : D ⊆ E)
    (h : NestR r (E \ D)) : NestR (rkf (ext E D k r hr)) E := by
  intro F G hF hG
  rcases ext_cf hD hF with rfl | ⟨hF1, hF2⟩
  · left; simp
  rcases ext_cf hD hG with rfl | ⟨hG1, hG2⟩
  · right; simp
  rcases h _ _ hF2 hG2 with h1 | h1
  · left
    intro x hx
    by_cases hxD : x ∈ D
    · exact hG1 hxD
    · exact (mem_sdiff.1 (h1 (mem_sdiff.2 ⟨hx, hxD⟩))).1
  · right
    intro x hx
    by_cases hxD : x ∈ D
    · exact hF1 hxD
    · exact (mem_sdiff.1 (h1 (mem_sdiff.2 ⟨hx, hxD⟩))).1

lemma free_rk {E X : Finset α} (hX : X ⊆ E) : rkf (Matroid.freeOn (E : Set α)) X = X.card :=
  (indep_iff_rkf _ _).1 (Matroid.freeOn_indep (by exact_mod_cast hX))

lemma free_nestR (E : Finset α) : NestR (rkf (Matroid.freeOn (E : Set α))) E := by
  have : ∀ F, CF (rkf (Matroid.freeOn (E : Set α))) E F → F = ∅ := by
    rintro F ⟨h1, -, h3⟩
    by_contra h0
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 h0
    have h4 := h3 e he
    have h5 := card_erase_add_one he
    rw [free_rk h1, free_rk ((erase_subset _ _).trans h1)] at h4
    omega
  intro F G hF _
  left; rw [this F hF]; simp

/-! ### Chain words -/

variable {r : Finset α → ℕ}

lemma QW_append (T : Finset α) (L M : List (Finset α)) :
    QW r T (L ++ M) = QW r T L * QW r (T ∪ un L) M := by
  induction L generalizing T with
  | nil => simp [QW]
  | cons B L ih => simp [QW, ih, union_assoc]

lemma IsRk.qw_flat (h : IsRk r) (L : List (Finset α)) : ∀ T, QW r T L ≠ 0 →
    ∀ e ∈ un L, r (insert e T) ≠ r T := by
  induction L with
  | nil => intro T _ e he; simp at he
  | cons B L ih =>
    intro T hT e he
    rw [QW] at hT
    have h2 : rk1 r T B := by
      by_contra hh; rw [ite_eq_right hh, zero_mul] at hT; exact hT rfl
    rcases mem_union.1 he with he | he
    · exact h2.1 e he
    · intro h3
      exact ih _ (right_ne_zero_of_mul hT) e he (h.up subset_union_left h3)

lemma qw_shift {r' : Finset α → ℕ} (D S : Finset α) (c : ℕ)
    (h : ∀ X ⊆ S, r (D ∪ X) = c + r' X) (L : List (Finset α)) :
    ∀ T, T ∪ un L ⊆ S → QW r (D ∪ T) L = QW r' T L := by
  induction L with
  | nil => intro T _; rfl
  | cons B L ih =>
    intro T hT
    rw [un_cons, ← union_assoc] at hT
    have hTB : T ∪ B ⊆ S := subset_union_left.trans hT
    have hT' : T ⊆ S := subset_union_left.trans hTB
    have h1 : rk1 r (D ∪ T) B ↔ rk1 r' T B := by
      unfold rk1
      rw [union_assoc, h _ hTB, h _ hT']
      refine and_congr (forall₂_congr fun e he => ?_) (by omega)
      rw [← union_insert, h _ (insert_subset (hTB (mem_union_right _ he)) hT')]
      omega
    rw [QW, QW, union_assoc, ih _ hT]
    simp only [h1]

lemma un_singles (l : List α) : un (l.map fun x => ({x} : Finset α)) = l.toFinset := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, un_cons, ih, List.toFinset_cons, insert_eq]

lemma qw_singles (l : List α) : ∀ T : Finset α, l.Nodup → (∀ x ∈ l, x ∉ T) →
    (∀ X ⊆ T ∪ l.toFinset, r X = X.card) → QW r T (l.map fun x => ({x} : Finset α)) = 1 := by
  induction l with
  | nil => intro T _ _ _; rfl
  | cons a l ih =>
    intro T hn hd hX
    rw [List.nodup_cons] at hn
    have haT : a ∉ T := hd a (by simp)
    have h1 : r (insert a T) = T.card + 1 := by
      rw [hX _ (insert_subset (by simp) subset_union_left), card_insert_of_notMem haT]
    have h2 : r T = T.card := hX _ subset_union_left
    have h3 : rk1 r T {a} := by
      constructor
      · intro e he
        obtain rfl : e = a := by simpa using he
        omega
      · rw [union_comm, singleton_union]; omega
    rw [List.map_cons, QW, ite_eq_left h3, one_mul]
    apply ih _ hn.2
    · intro x hx hx2
      rcases mem_union.1 hx2 with h | h
      · exact hd x (by simp [hx]) h
      · obtain rfl : x = a := by simpa using h
        exact hn.1 hx
    · intro X hXs
      apply hX
      refine hXs.trans ?_
      rw [List.toFinset_cons]
      intro x; simp only [mem_union, mem_singleton, mem_insert]; tauto

lemma isComp_singles (l : List α) (hn : l.Nodup) :
    IsComp l.toFinset (l.map fun x => ({x} : Finset α)) := by
  refine ⟨?_, ?_, un_singles l⟩
  · intro B hB
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hB
    exact singleton_nonempty x
  · rw [List.pairwise_map]
    exact hn.imp fun h => by simpa using h

/-- Counting identity behind the number of nested matroids. -/
lemma count_nested (S : Finset α) :
    1 + ∑ D ∈ S.powerset with 2 ≤ D.card, (D.card - 1) * (S \ D).card.factorial =
      S.card.factorial := by
  have h1 : ∑ D ∈ S.powerset with 2 ≤ D.card, (D.card - 1) * (S \ D).card.factorial =
      ∑ m ∈ range (S.card + 1), S.card.choose m * ((m - 1) * (S.card - m).factorial) := by
    rw [sum_filter]
    have := sum_powerset_apply_card (fun m => (m - 1) * (S.card - m).factorial) (x := S)
    simp only [smul_eq_mul] at this
    rw [← this]
    refine sum_congr rfl fun D hD => ?_
    rw [card_sdiff_of_subset (mem_powerset.1 hD)]
    split_ifs with h
    · rfl
    · have : D.card - 1 = 0 := by omega
      rw [this, zero_mul]
  rw [h1]
  generalize S.card = n
  have h2 : ∀ m, m ≤ n → ((∑ i ∈ range (m + 1), n.choose i * ((i - 1) * (n - i).factorial) : ℕ)
      : ℚ) = n.factorial * (1 - 1 / m.factorial) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ, Nat.cast_add, ih (by omega)]
      have h3 := Nat.choose_mul_factorial_mul_factorial hm
      have h4 : ((n.choose (m + 1) : ℚ)) * (m + 1).factorial * (n - (m + 1)).factorial
        = n.factorial := by exact_mod_cast h3
      rw [← h4]
      have h5 : ((m + 1).factorial : ℚ) = (m + 1) * m.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h6 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have h7 : (m + 1 : ℚ) ≠ 0 := by positivity
      rw [h5]
      push_cast [Nat.add_sub_cancel]
      field_simp
      ring
  have h3 := h2 n le_rfl
  have h4 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h5 : ((1 + ∑ i ∈ range (n + 1), n.choose i * ((i - 1) * (n - i).factorial) : ℕ) : ℚ)
      = n.factorial := by
    rw [Nat.cast_add, h3]; field_simp; ring
  exact_mod_cast h5

/-- A family of `|S|!` loopless nested matroids on `S`, linearly independent against chain words. -/
def Fam {α : Type} [DecidableEq α] (S : Finset α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (N : ι → Matroid α), Fintype.card ι = S.card.factorial ∧
    (∀ i, (N i).E = S ∧ (N i).Loopless ∧ NestR (rkf (N i)) S) ∧
    ∀ a : ι → ℚ, (∀ L ∈ comps S, ∑ i, a i * QW (rkf (N i)) ∅ L = 0) → ∀ i, a i = 0

theorem fam {α : Type} [DecidableEq α] (S : Finset α) : Fam S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n IH =>
  subst hn
  let I := {D : Finset α // D ∈ S.powerset.filter fun D => 2 ≤ D.card}
  letI fI : Fintype I := Finset.Subtype.fintype _
  have hI : ∀ D : I, D.1 ⊆ S ∧ 2 ≤ D.1.card := fun D => by
    have h := mem_filter.1 D.2
    exact ⟨mem_powerset.1 h.1, h.2⟩
  have IH' : ∀ D : I, Fam (S \ D.1) := fun D => by
    refine IH _ ?_ (S \ D.1) rfl
    have := card_sdiff_add_card_eq_card (hI D).1
    have := (hI D).2
    omega
  choose ι fι N hcard hN hind using IH'
  let J := Option (Σ D : I, Fin (D.1.card - 1) × ι D)
  letI fS : ∀ D : I, Fintype (Fin (D.1.card - 1) × ι D) := fun D => inferInstance
  letI fJ : Fintype J := inferInstanceAs (Fintype (Option (Σ D : I, Fin (D.1.card - 1) × ι D)))
  let M : J → Matroid α := fun x => match x with
    | none => Matroid.freeOn (S : Set α)
    | some ⟨D, k, j⟩ => ext S D.1 (k.val + 1) (rkf (N D j)) (isRk_rkf _)
  have hM0 : ∀ X ⊆ S, rkf (M none) X = X.card := fun X hX => free_rk hX
  have hM1 : ∀ (D : I) (k : Fin (D.1.card - 1)) (j : ι D), ∀ X ⊆ S,
      rkf (M (some ⟨D, k, j⟩)) X = min X.card (k.val + 1 + rkf (N D j) (X \ D.1)) :=
    fun D k j X hX => ext_rk hX
  refine ⟨J, fJ, M, ?_, ?_, ?_⟩
  · change Fintype.card (Option (Σ D : I, Fin (D.1.card - 1) × ι D)) = _
    rw [Fintype.card_option, Fintype.card_sigma, ← count_nested S, add_comm]
    congr 1
    rw [← sum_coe_sort]
    refine sum_congr rfl fun D _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
  · rintro (_ | ⟨D, k, j⟩)
    · refine ⟨rfl, loopless_of_rkf _ S rfl fun e he => ?_, free_nestR S⟩
      rw [hM0 _ (by simpa using he), card_singleton]
    · refine ⟨rfl, loopless_of_rkf _ S rfl fun e he => ?_, ext_nestR (hI D).1 (hN D j).2.2⟩
      rw [hM1 _ _ _ _ (by simpa using he), card_singleton]; omega
  · intro a ha
    have hsome : ∀ n (D : I), D.1.card = n → ∀ k j, a (some ⟨D, k, j⟩) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro D hDn k
      subst hDn
      obtain ⟨hDS, hD2⟩ := hI D
      apply hind D fun j => a (some ⟨D, k, j⟩)
      intro L hL
      have hLc := mem_comps.1 hL
      have hk := k.isLt
      obtain ⟨C, hCD, hCk⟩ := exists_subset_card_eq (s := D.1) (n := k.val) (by omega)
      let w : List (Finset α) := (C.toList.map fun x => ({x} : Finset α)) ++ [D.1 \ C]
      have hunC : un (C.toList.map fun x => ({x} : Finset α)) = C := by
        rw [un_singles, toList_toFinset]
      have hunw : un w = D.1 := by
        simp only [w, un_append, hunC, un_cons, un_nil, union_empty]
        exact union_sdiff_of_subset hCD
      have hlen : w.length = k.val + 1 := by simp [w, hCk]
      have hBc := card_sdiff_add_card_eq_card hCD
      have hwL : w ++ L ∈ comps S := by
        rw [mem_comps, isComp_append, hunw, hLc.2.2]
        refine ⟨?_, hLc, disjoint_sdiff, union_sdiff_of_subset hDS⟩
        rw [← hunw, hunw, isComp_append, hunC]
        have h1 := isComp_singles C.toList C.nodup_toList
        rw [toList_toFinset] at h1
        refine ⟨h1, ⟨?_, by simp, rfl⟩, by simpa using disjoint_sdiff, ?_⟩
        · intro B hB
          obtain rfl : B = D.1 \ C := by simpa using hB
          exact card_pos.1 (by omega)
        · simpa using union_sdiff_of_subset hCD
      rw [← ha _ hwL]
      refine Fintype.sum_of_injective (fun j => (some ⟨D, k, j⟩ : J)) ?_ _ _ ?_ ?_
      · intro j j' h; simpa using h
      · -- other members of the family do not contribute
        intro x hx
        by_cases hax : a x = 0
        · rw [hax, zero_mul]
        by_cases hQ : QW (rkf (M x)) ∅ (w ++ L) = 0
        · rw [hQ, mul_zero]
        exfalso
        rw [QW_append, empty_union, hunw] at hQ
        have hQ1 := (isRk_rkf (M x)).qw_rank w ∅ (left_ne_zero_of_mul hQ)
        have hQ2 := (isRk_rkf (M x)).qw_flat L D.1 (right_ne_zero_of_mul hQ)
        rw [empty_union, hunw, (isRk_rkf (M x)).empty, hlen, zero_add] at hQ1
        match x, hx, hax, hQ1, hQ2 with
        | none, _, _, hQ1, _ =>
          rw [hM0 _ hDS] at hQ1; omega
        | some ⟨D', k', j'⟩, hx, hax, hQ1, hQ2 =>
          rw [hM1 _ _ _ _ hDS] at hQ1
          have hsub : D'.1 ⊆ D.1 := by
            intro e he
            by_contra heD
            have heS := (hI D').1 he
            apply hQ2 e (by rw [hLc.2.2]; exact mem_sdiff.2 ⟨heS, heD⟩)
            rw [hM1 _ _ _ _ hDS, hM1 _ _ _ _ (insert_subset heS hDS), insert_sdiff_of_mem _ he,
              card_insert_of_notMem heD]
            omega
          have hge : D.1.card ≤ D'.1.card := by
            by_contra hlt
            exact hax (ih _ (not_le.1 hlt) D' rfl k' j')
          have hDD : D' = D := Subtype.ext (eq_of_subset_of_card_le hsub hge)
          subst hDD
          rw [Finset.sdiff_self, (isRk_rkf _).empty] at hQ1
          have hkk : k' = k := Fin.ext (by omega)
          subst hkk
          exact hx ⟨j', rfl⟩
      · intro j
        congr 1
        rw [QW_append, empty_union, hunw]
        have h1 : QW (rkf (M (some ⟨D, k, j⟩))) ∅ w = 1 := by
          have hCS := hCD.trans hDS
          simp only [w]
          rw [QW_append, empty_union, hunC, qw_singles _ _ C.nodup_toList (by simp), one_mul, QW,
            QW, mul_one, ite_eq_left]
          · constructor
            · intro e he
              obtain ⟨heD, heC⟩ := mem_sdiff.1 he
              rw [hM1 _ _ _ _ hCS, hM1 _ _ _ _ (insert_subset (hDS heD) hCS),
                card_insert_of_notMem heC]
              omega
            · rw [union_sdiff_of_subset hCD, hM1 _ _ _ _ hCS, hM1 _ _ _ _ hDS, Finset.sdiff_self,
                (isRk_rkf _).empty]
              omega
          · intro X hX
            rw [empty_union, toList_toFinset] at hX
            have := card_le_card hX
            rw [hM1 _ _ _ _ (hX.trans hCS)]; omega
        rw [h1, one_mul]
        have h2 := qw_shift (r := rkf (M (some ⟨D, k, j⟩))) (r' := rkf (N D j)) D.1 (S \ D.1)
          (k.val + 1) ?_ L ∅ (by rw [empty_union, hLc.2.2])
        · rw [union_empty] at h2; exact h2.symm
        · intro X hX
          have hXD : Disjoint D.1 X := disjoint_sdiff.mono_right hX
          have h3 := (isRk_rkf (N D j)).le_card X
          rw [hM1 _ _ _ _ (union_subset hDS (hX.trans sdiff_subset)), union_sdiff_left,
            sdiff_eq_self_of_disjoint hXD.symm, card_union_of_disjoint hXD]
          omega
    rintro (_ | ⟨D, k, j⟩)
    · have h1 := isComp_singles S.toList S.nodup_toList
      rw [toList_toFinset] at h1
      have h2 := ha _ (mem_comps.2 h1)
      rw [Fintype.sum_eq_single none] at h2
      · rw [qw_singles _ _ S.nodup_toList (by simp)] at h2
        · simpa using h2
        · intro X hX
          rw [empty_union, toList_toFinset] at hX
          exact hM0 X hX
      · rintro (_ | ⟨D, k, j⟩) hx
        · exact absurd rfl hx
        · rw [hsome _ D rfl k j, zero_mul]
    · exact hsome _ D rfl k j

end Family

end Swarm
