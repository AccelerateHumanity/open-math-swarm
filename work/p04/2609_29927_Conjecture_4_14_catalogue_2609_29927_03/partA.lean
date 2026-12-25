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

end Swarm
