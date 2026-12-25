import Mathlib

namespace Swarm

open TopologicalSpace

/-- The axioms (C0)-(C4) of a contact relation on a Boolean algebra. A Boolean contact algebra
(BCA) is a Boolean algebra `B` together with a relation `C` with `IsContact C`. -/
structure IsContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  c0 : ∀ x, ¬ C ⊥ x
  c1 : ∀ x y, x ≤ y → x ≠ ⊥ → C x y
  c2 : ∀ x y, C x y → C y x
  c3 : ∀ x y, x ≤ y → ∀ z, C z x → C z y
  c4 : ∀ x y z, C x (y ⊔ z) → C x y ∨ C x z

/-- The overlap relation: `x` and `y` have non-zero meet. -/
def Overlap {B : Type*} [BooleanAlgebra B] (x y : B) : Prop := x ⊓ y ≠ ⊥

/-- Non-tangential inclusion `x ≪ y`: `x` is not in contact with the complement of `y`. -/
def WB {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x y : B) : Prop := ¬ C x yᶜ

/-- `Y` covers `X`: every `y ∈ Y` has some `x ∈ X` with `x ≤ y`. -/
def Covers {B : Type*} [BooleanAlgebra B] (Y X : Set B) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Condition (r1): any two different members are comparable under `≪`. -/
def WBChain {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u = v ∨ WB C u v ∨ WB C v u

/-- Abstractive sets: (r0) zero is not a member, (r1), and (A) no non-zero region is below all
members. (The paper prints (A) without "non-zero"; since zero is below everything, no set would
satisfy the printed formula, so "non-zero" is clearly meant.) -/
def IsAbstractive {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ⊥ ∉ A ∧ WBChain C A ∧ ¬ ∃ x : B, x ≠ ⊥ ∧ ∀ y ∈ A, x ≤ y

/-- Whitehead representatives: abstractive sets `A` such that every abstractive set covered
by `A` covers `A` (condition (3.1) of the paper). -/
def IsWRep {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  IsAbstractive C A ∧ ∀ D : Set B, IsAbstractive C D → Covers A D → Covers D A

/-- The Boolean algebra is complete: every subset has a least upper bound. -/
def IsCompleteBA (B : Type*) [BooleanAlgebra B] : Prop := ∀ S : Set B, ∃ s, IsLUB S s

/-- The algebra has no atoms: every non-zero `x` has a non-zero `y < x`. -/
def NoAtoms (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ x : B, x ≠ ⊥ → ∃ y : B, y ≠ ⊥ ∧ y < x

/-- R. Gruszczynski and S. Jockwich Martinez, "Grzegorczyk and Whitehead points: the story
continues" (arXiv:2303.08664), Problem 1, answered affirmatively: there is an incomplete Boolean
contact algebra in which contact is the overlap relation and there exists a W-representative. -/
def Statement : Prop :=
  ∃ (B : Type) (_ : BooleanAlgebra B) (C : B → B → Prop),
    IsContact C ∧ ¬ IsCompleteBA B ∧ (∀ x y, C x y ↔ Overlap x y) ∧ ∃ A : Set B, IsWRep C A

section general
variable {B : Type*} [BooleanAlgebra B]

lemma isContact_overlap : IsContact (Overlap (B := B)) where
  c0 := fun x h => h (bot_inf_eq _)
  c1 := fun x y hxy hx h => hx (by rwa [inf_eq_left.2 hxy] at h)
  c2 := fun x y h h' => h (by rwa [inf_comm])
  c3 := fun x y hxy z h h' => h (le_bot_iff.1 (h' ▸ inf_le_inf_left z hxy))
  c4 := by
    intro x y z h
    by_contra hn
    unfold Overlap at hn h
    push Not at hn
    exact h (by rw [inf_sup_left, hn.1, hn.2, sup_bot_eq])

/-- For overlap, non-tangential inclusion is the order. -/
lemma WB_overlap {x y : B} : WB Overlap x y ↔ x ≤ y := by
  unfold WB Overlap
  rw [not_not, ← sdiff_eq, sdiff_eq_bot_iff]

/-- For overlap contact, an abstractive set is a W-representative exactly when the filter it
generates is an ultrafilter. -/
theorem isWRep_overlap_iff [Nontrivial B] {A : Set B} :
    IsWRep Overlap A ↔ IsAbstractive Overlap A ∧
      ∀ u : B, (∃ a ∈ A, a ≤ u) ∨ (∃ a ∈ A, a ≤ uᶜ) := by
  constructor
  · rintro ⟨hA, hW⟩
    refine ⟨hA, fun u => ?_⟩
    by_cases h : ∃ a ∈ A, a ⊓ u = ⊥
    · obtain ⟨a, ha, h0⟩ := h
      exact .inr ⟨a, ha, le_compl_iff_disjoint_right.2 (disjoint_iff.2 h0)⟩
    push Not at h
    left
    have hD : IsAbstractive Overlap ((fun a => a ⊓ u) '' A) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨a, ha, h0⟩
        exact h a ha h0
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rcases hA.2.1 a ha b hb with h1 | h1 | h1
        · exact .inl (by rw [h1])
        · exact .inr (.inl (WB_overlap.2 (inf_le_inf_right u (WB_overlap.1 h1))))
        · exact .inr (.inr (WB_overlap.2 (inf_le_inf_right u (WB_overlap.1 h1))))
      · rintro ⟨x, hx, hxD⟩
        exact hA.2.2 ⟨x, hx, fun a ha => (hxD _ ⟨a, ha, rfl⟩).trans inf_le_left⟩
    have hne : A.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      subst hn
      exact hA.2.2 ⟨⊤, top_ne_bot, by simp⟩
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb, hle⟩ := hW _ hD (fun a ha => ⟨_, ⟨a, ha, rfl⟩, inf_le_left⟩) _ ⟨a, ha, rfl⟩
    exact ⟨b, hb, hle.trans inf_le_right⟩
  · rintro ⟨hA, hU⟩
    refine ⟨hA, fun D hD hAD d hd => ?_⟩
    rcases hU d with h | ⟨a, ha, hle⟩
    · exact h
    · exfalso
      obtain ⟨e, he, hea⟩ := hAD a ha
      have hed : e ≤ dᶜ := hea.trans hle
      have key : ∀ x : B, x ≤ d → x ≤ dᶜ → x = ⊥ := fun x h1 h2 =>
        le_bot_iff.1 ((le_inf h1 h2).trans (inf_compl_eq_bot).le)
      rcases hD.2.1 d hd e he with h1 | h1 | h1
      · exact hD.1 (key d le_rfl (h1.le.trans hed) ▸ hd)
      · exact hD.1 (key d le_rfl ((WB_overlap.1 h1).trans hed) ▸ hd)
      · exact hD.1 (key e (WB_overlap.1 h1) hed ▸ he)

end general

/-- Sequences in `K` that are eventually `⊥` or eventually `⊤`. For the two-element algebra `K`
this is the algebra of finite and cofinite sets of natural numbers. -/
def EC (K : Type*) [BooleanAlgebra K] : BooleanSubalgebra (ℕ → K) where
  carrier := {x | (∃ N, ∀ n ≥ N, x n = ⊥) ∨ (∃ N, ∀ n ≥ N, x n = ⊤)}
  supClosed' := by
    intro x hx y hy
    rcases hx with ⟨N, hN⟩ | ⟨N, hN⟩ <;> rcases hy with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact .inl ⟨max N M, fun n hn => by
        simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · exact .inr ⟨M, fun n hn => by simp [hM n hn]⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
  infClosed' := by
    intro x hx y hy
    rcases hx with ⟨N, hN⟩ | ⟨N, hN⟩ <;> rcases hy with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨M, fun n hn => by simp [hM n hn]⟩
    · exact .inr ⟨max N M, fun n hn => by
        simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  compl_mem' := by
    intro x hx
    rcases hx with ⟨N, hN⟩ | ⟨N, hN⟩
    · exact .inr ⟨N, fun n hn => by simp [hN n hn]⟩
    · exact .inl ⟨N, fun n hn => by simp [hN n hn]⟩
  bot_mem' := .inl ⟨0, fun n _ => rfl⟩

section EC
variable {K : Type*} [BooleanAlgebra K]

/-- The sequence with value `c` at `i` and `⊥` elsewhere. -/
def single (i : ℕ) (c : K) : EC K :=
  ⟨fun n => if n = i then c else ⊥, .inl ⟨i + 1, fun n hn => ite_eq_right (by omega)⟩⟩

/-- The tail: `⊤` from `n` on, `⊥` before `n`. -/
def tail (K : Type*) [BooleanAlgebra K] (n : ℕ) : EC K :=
  ⟨fun m => if n ≤ m then ⊤ else ⊥, .inr ⟨n, fun _ hm => ite_eq_left hm⟩⟩

lemma tail_anti {m n : ℕ} (h : m ≤ n) : tail K n ≤ tail K m := by
  intro k
  change (if n ≤ k then (⊤ : K) else ⊥) ≤ if m ≤ k then ⊤ else ⊥
  by_cases h1 : n ≤ k
  · rw [ite_eq_left (h.trans h1)]; exact le_top
  · rw [ite_eq_right h1]; exact bot_le

lemma tail_le {n : ℕ} {x : EC K} (h : ∀ m ≥ n, x.1 m = ⊤) : tail K n ≤ x := by
  intro k
  change (if n ≤ k then (⊤ : K) else ⊥) ≤ x.1 k
  by_cases h1 : n ≤ k
  · rw [h k h1]; exact le_top
  · rw [ite_eq_right h1]; exact bot_le

instance [Nontrivial K] : Nontrivial (EC K) :=
  ⟨⟨⊥, ⊤, fun h => bot_ne_top (congrFun (congrArg Subtype.val h) 0 : (⊥ : K) = ⊤)⟩⟩

/-- The tails form a W-representative for overlap contact. -/
theorem isWRep_tails [Nontrivial K] : IsWRep Overlap (Set.range (tail K)) := by
  rw [isWRep_overlap_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨n, hn⟩
    have h : (if n ≤ n then (⊤ : K) else ⊥) = ⊥ := congrFun (congrArg Subtype.val hn) n
    rw [ite_eq_left le_rfl] at h
    exact top_ne_bot h
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with h | h
    · exact .inr (.inr (WB_overlap.2 (tail_anti h)))
    · exact .inr (.inl (WB_overlap.2 (tail_anti h)))
  · rintro ⟨x, hx, hxT⟩
    refine hx (Subtype.ext (funext fun k => le_bot_iff.1 ?_))
    have h : x.1 k ≤ if k + 1 ≤ k then (⊤ : K) else ⊥ := hxT _ ⟨k + 1, rfl⟩ k
    rwa [ite_eq_right (by omega)] at h
  · intro u
    rcases u.2 with ⟨N, hN⟩ | ⟨N, hN⟩
    · refine .inr ⟨_, ⟨N, rfl⟩, tail_le fun m hm => ?_⟩
      change (u.1 m)ᶜ = ⊤
      rw [hN m hm, compl_bot]
    · exact .inl ⟨_, ⟨N, rfl⟩, tail_le hN⟩

/-- `EC K` is incomplete: the unit sequences at the even places have no least upper bound. -/
theorem not_complete_EC [Nontrivial K] : ¬ IsCompleteBA (EC K) := by
  intro h
  obtain ⟨s, hs, hl⟩ := h (Set.range fun i : ℕ => single (2 * i) (⊤ : K))
  have hev : ∀ i, s.1 (2 * i) = ⊤ := fun i => top_le_iff.1 (by
    have h1 : (if 2 * i = 2 * i then (⊤ : K) else ⊥) ≤ s.1 (2 * i) := hs ⟨i, rfl⟩ (2 * i)
    rwa [ite_eq_left rfl] at h1)
  rcases s.2 with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact top_ne_bot ((hev N).symm.trans (hN (2 * N) (by omega)))
  · have hub : s ⊓ (single (2 * N + 1) (⊤ : K))ᶜ ∈
        upperBounds (Set.range fun i : ℕ => single (2 * i) (⊤ : K)) := by
      rintro _ ⟨i, rfl⟩
      refine le_inf (hs ⟨i, rfl⟩) fun k => ?_
      change (if k = 2 * i then (⊤ : K) else ⊥) ≤ (if k = 2 * N + 1 then (⊤ : K) else ⊥)ᶜ
      by_cases hk : k = 2 * i
      · rw [ite_eq_right (show ¬ k = 2 * N + 1 by omega), compl_bot]; exact le_top
      · rw [ite_eq_right hk]; exact bot_le
    have h1 : s.1 (2 * N + 1) ≤ (if 2 * N + 1 = 2 * N + 1 then (⊤ : K) else ⊥)ᶜ :=
      ((hl hub).trans inf_le_right) (2 * N + 1)
    rw [ite_eq_left rfl, compl_top, hN _ (by omega)] at h1
    exact top_ne_bot (le_bot_iff.1 h1)

lemma noAtoms_EC (hK : NoAtoms K) : NoAtoms (EC K) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ ⊥ := by
    by_contra hn
    push Not at hn
    exact hx (Subtype.ext (funext hn))
  obtain ⟨c, hc, hlt⟩ := hK _ hi
  have hval : (single i c).1 i = c := ite_eq_left rfl
  refine ⟨single i c, fun h => hc ?_, lt_of_le_of_ne (fun k => ?_) fun h => hlt.ne ?_⟩
  · rw [← hval, h]; rfl
  · change (if k = i then c else ⊥) ≤ x.1 k
    by_cases hk : k = i
    · rw [ite_eq_left hk, hk]; exact hlt.le
    · rw [ite_eq_right hk]; exact bot_le
  · rw [← hval, h]

end EC

/-- The atomless algebra of clopen subsets of the Cantor space. -/
abbrev K0 := Clopens (ℕ → Bool)

lemma noAtoms_K0 : NoAtoms K0 := by
  intro U hU
  obtain ⟨x, hx⟩ : (U : Set (ℕ → Bool)).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hU (SetLike.coe_injective (by simpa using hne))
  have ht : Filter.Tendsto (fun n => Function.update x n (!x n)) Filter.atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [Function.update_of_ne hn.ne]
  obtain ⟨n, hn⟩ := (ht.eventually (U.isOpen.mem_nhds hx)).exists
  let V : K0 := ⟨{w | w n = x n}, (isClopen_discrete {x n}).preimage (continuous_apply n)⟩
  have hxV : x ∈ U ⊓ V := ⟨hx, rfl⟩
  refine ⟨U ⊓ V, fun h0 => ?_, lt_of_le_of_ne inf_le_left fun h0 => ?_⟩
  · rw [h0] at hxV; exact hxV
  · have : Function.update x n (!x n) ∈ U ⊓ V := by rw [h0]; exact hn
    have h2 : Function.update x n (!x n) n = x n := this.2
    simp at h2

lemma K0_top_ne : (⊤ : K0) ≠ ⊥ := fun h => by
  have : (fun _ => false : ℕ → Bool) ∈ (⊤ : K0) := trivial
  rw [h] at this; exact this


/-- The algebra can moreover be chosen atomless. -/
theorem solution_atomless :
    ∃ (B : Type) (_ : BooleanAlgebra B) (C : B → B → Prop),
      IsContact C ∧ NoAtoms B ∧ ¬ IsCompleteBA B ∧ (∀ x y, C x y ↔ Overlap x y) ∧
        ∃ A : Set B, IsWRep C A :=
  haveI : Nontrivial K0 := ⟨⟨⊤, ⊥, K0_top_ne⟩⟩
  ⟨EC K0, inferInstance, Overlap, isContact_overlap, noAtoms_EC noAtoms_K0, not_complete_EC,
    fun _ _ => Iff.rfl, _, isWRep_tails⟩

/-- Every non-zero region of `EC Prop` (finite and cofinite sets) contains an atom, although this
algebra has a W-representative by `isWRep_tails`; so Corollary 3.1 of the paper fails. -/
theorem atomic_EC_Prop (x : EC Prop) (hx : x ≠ ⊥) : ∃ a ≤ x, IsAtom a := by
  obtain ⟨i, hi⟩ : ∃ i, x.1 i := by
    by_contra hn
    push Not at hn
    exact hx (Subtype.ext (funext fun i => propext ⟨fun h => hn i h, False.elim⟩))
  have hval : ∀ k, (single i True).1 k → k = i := fun k hk => by
    by_contra hne
    have : (if k = i then True else (⊥ : Prop)) := hk
    rw [ite_eq_right hne] at this
    exact this
  refine ⟨single i True, fun k hk => (hval k hk) ▸ hi, fun h => ?_, fun y hy => ?_⟩
  · have h1 : (if i = i then True else (⊥ : Prop)) = ⊥ := congrFun (congrArg Subtype.val h) i
    rw [ite_eq_left rfl] at h1
    exact h1.mp trivial
  · refine Subtype.ext (funext fun k => propext ⟨fun hk => ?_, False.elim⟩)
    have hki := hval k (hy.le k hk)
    subst hki
    refine hy.not_ge fun m hm => ?_
    rw [hval m hm]; exact hk

theorem solution : Statement :=
  ⟨EC Prop, inferInstance, Overlap, isContact_overlap, not_complete_EC, fun _ _ => Iff.rfl, _,
    isWRep_tails⟩

/-! Checks for the review of the meaning of `Statement` (appended to a copy of solution.lean). -/

/-- With (A) as literally printed (zero allowed) no set is abstractive. -/
theorem literalA_never {B : Type*} [BooleanAlgebra B] (A : Set B) :
    ¬ ¬ ∃ x : B, ∀ y ∈ A, x ≤ y := fun h => h ⟨⊥, fun _ _ => bot_le⟩

/-- An abstractive set in a non-trivial algebra is non-empty and has no least member. -/
theorem abstractive_no_least {B : Type*} [BooleanAlgebra B] [Nontrivial B] {C : B → B → Prop}
    {A : Set B} (h : IsAbstractive C A) : A.Nonempty ∧ ¬ ∃ x ∈ A, ∀ y ∈ A, x ≤ y := by
  refine ⟨?_, fun ⟨x, hx, hl⟩ => h.2.2 ⟨x, fun h0 => h.1 (h0 ▸ hx), hl⟩⟩
  by_contra hn
  rw [Set.not_nonempty_iff_eq_empty] at hn
  subst hn
  exact h.2.2 ⟨⊤, top_ne_bot, by simp⟩

/-- The tails are covered by every set with (r0), (r1) that they cover: (A) is not needed for `D`. -/
theorem tails_minimal_without_A {K : Type*} [BooleanAlgebra K] [Nontrivial K] (D : Set (EC K))
    (h0 : ⊥ ∉ D) (h1 : WBChain Overlap D) (hc : Covers (Set.range (tail K)) D) :
    Covers D (Set.range (tail K)) := by
  by_cases hA : ∃ x : EC K, x ≠ ⊥ ∧ ∀ y ∈ D, x ≤ y
  · obtain ⟨x, hx, hl⟩ := hA
    refine absurd ⟨x, hx, fun t ht => ?_⟩ (isWRep_tails (K := K)).1.2.2
    obtain ⟨d, hd, hle⟩ := hc t ht
    exact (hl d hd).trans hle
  · exact isWRep_tails.2 D ⟨h0, h1, hA⟩ hc

/-- The one-element algebra is complete, so it cannot witness `Statement`. -/
theorem trivial_is_complete (B : Type*) [BooleanAlgebra B] [Subsingleton B] : IsCompleteBA B :=
  fun _ => ⟨⊥, fun _ _ => (Subsingleton.elim _ _).le, fun _ _ => bot_le⟩

#print axioms solution
#print axioms solution_atomless
#print axioms isWRep_overlap_iff
#print axioms atomic_EC_Prop
#print axioms literalA_never
#print axioms abstractive_no_least
#print axioms tails_minimal_without_A
#print axioms trivial_is_complete
end Swarm
