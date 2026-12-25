import Mathlib

namespace Swarm

universe u

/-- The axioms (C0)-(C4) of a contact relation on a Boolean algebra. A Boolean contact algebra
(BCA) is a Boolean algebra `B` together with a relation `C` with `IsContact C`. -/
structure IsContact {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop where
  c0 : ∀ x, ¬ C ⊥ x
  c1 : ∀ x y, x ≤ y → x ≠ ⊥ → C x y
  c2 : ∀ x y, C x y → C y x
  c3 : ∀ x y, x ≤ y → ∀ z, C z x → C z y
  c4 : ∀ x y z, C x (y ⊔ z) → C x y ∨ C x z

/-- Non-tangential inclusion `x ≪ y`: `x` is not in contact with the complement of `y`. -/
def WB {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (x y : B) : Prop := ¬ C x yᶜ

/-- The generalized interpolation axiom (GIA): if `x ≪ y` for all `y ∈ Y`, then some `z` has
`x ≪ z` and `z ≪ y` for all `y ∈ Y`. -/
def GenInterpolation {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop :=
  ∀ (x : B) (Y : Set B), (∀ y ∈ Y, WB C x y) → ∃ z, WB C x z ∧ ∀ y ∈ Y, WB C z y

/-- The coherence axiom (C6): `x ∉ {0,1}` implies `x C -x`. -/
def Coherence {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) : Prop :=
  ∀ x : B, x ≠ ⊥ → x ≠ ⊤ → C x xᶜ

/-- `Y` covers `X`: every `y ∈ Y` has some `x ∈ X` with `x ≤ y`. -/
def Covers {B : Type*} [BooleanAlgebra B] (Y X : Set B) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Condition (r1): any two different members are comparable under `≪`. -/
def WBChain {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u = v ∨ WB C u v ∨ WB C v u

/-- Abstractive sets: (r0) `0 ∉ A`, (r1), and (A) no non-zero region is below all members.
The paper prints (A) without the word "non-zero"; since `0` is below everything, no set would be
abstractive under that literal reading, against all examples of the paper. -/
def IsAbstractive {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  ⊥ ∉ A ∧ WBChain C A ∧ ¬ ∃ x : B, x ≠ ⊥ ∧ ∀ y ∈ A, x ≤ y

/-- Whitehead representatives: abstractive sets `A` such that every abstractive set covered
by `A` covers `A` (condition (3.1) of the paper). -/
def IsWRep {B : Type*} [BooleanAlgebra B] (C : B → B → Prop) (A : Set B) : Prop :=
  IsAbstractive C A ∧ ∀ D : Set B, IsAbstractive C D → Covers A D → Covers D A

/-- R. Gruszczynski and S. Jockwich Martinez, "Grzegorczyk and Whitehead points: the story
continues" (arXiv:2303.08664), Problem 6: is there a Boolean contact algebra in which both (GIA)
and (C6) hold and which has at least one W-representative? `Statement` says that there is one;
it is refuted below. `Nontrivial B` (that is, `0 ≠ 1`) only excludes the one-element algebra, in
which the empty set would vacuously be abstractive; the paper notes that abstractive sets are
infinite. `no_nonempty_abstractive` below does not need it. -/
def Statement : Prop :=
  ∃ (B : Type u) (_ : BooleanAlgebra B) (_ : Nontrivial B) (C : B → B → Prop),
    IsContact C ∧ GenInterpolation C ∧ Coherence C ∧ ∃ A : Set B, IsWRep C A

section
variable {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}

lemma WB.le (h : IsContact C) {x y : B} (hw : WB C x y) : x ≤ y := by
  by_contra hn
  have h1 : x ⊓ yᶜ ≠ ⊥ := fun h0 => hn (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h0)
  exact hw (h.c2 _ _ (h.c3 _ _ inf_le_left _ (h.c2 _ _ (h.c1 _ _ inf_le_right h1))))

/-- Under (GIA) and (C6), `x ≪ y` holds only if `x = 0` or `y = 1`. -/
theorem wb_trivial (h : IsContact C) (hG : GenInterpolation C) (h6 : Coherence C) {x y : B}
    (hw : WB C x y) : x = ⊥ ∨ y = ⊤ := by
  obtain ⟨z, hxz, hz⟩ := hG x {y | WB C x y} (fun _ hy => hy)
  have hzz : WB C z z := hz z hxz
  by_cases h0 : z = ⊥
  · subst h0
    exact Or.inl (le_bot_iff.1 (hxz.le h))
  by_cases h1 : z = ⊤
  · subst h1
    exact Or.inr (top_le_iff.1 ((hz y hw).le h))
  exact absurd (h6 z h0 h1) hzz

/-- The Boolean contact algebras with (GIA) and (C6) are exactly the Boolean algebras with the
largest contact relation, in which any two non-zero regions are in contact. -/
theorem gia_coherence_iff :
    (IsContact C ∧ GenInterpolation C ∧ Coherence C) ↔ ∀ x y, C x y ↔ x ≠ ⊥ ∧ y ≠ ⊥ := by
  constructor
  · rintro ⟨h, hG, h6⟩ x y
    constructor
    · intro hc
      exact ⟨fun hx => h.c0 y (hx ▸ hc), fun hy => h.c0 x (hy ▸ h.c2 _ _ hc)⟩
    · rintro ⟨hx, hy⟩
      by_contra hn
      have hw : WB C x yᶜ := by simpa [WB] using hn
      rcases wb_trivial h hG h6 hw with h0 | h1
      · exact hx h0
      · exact hy (compl_eq_top.1 h1)
  · intro hC
    have hW : ∀ x y : B, WB C x y ↔ x = ⊥ ∨ y = ⊤ := by
      intro x y
      simp only [WB, hC, ne_eq, compl_eq_bot]
      tauto
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x; simp [hC]
    · intro x y hxy hx
      exact (hC _ _).2 ⟨hx, fun hy => hx (le_bot_iff.1 (hy ▸ hxy))⟩
    · intro x y hc
      exact (hC _ _).2 ((hC _ _).1 hc).symm
    · intro x y hxy z hc
      have := (hC _ _).1 hc
      exact (hC _ _).2 ⟨this.1, fun hy => this.2 (le_bot_iff.1 (hy ▸ hxy))⟩
    · intro x y z hc
      simp only [hC, ne_eq, sup_eq_bot_iff] at hc ⊢
      tauto
    · intro x Y hY
      by_cases hx : x = ⊥
      · exact ⟨⊥, (hW _ _).2 (Or.inl hx), fun y _ => (hW _ _).2 (Or.inl rfl)⟩
      · refine ⟨⊤, (hW _ _).2 (Or.inr rfl), fun y hy => (hW _ _).2 (Or.inr ?_)⟩
        exact ((hW _ _).1 (hY y hy)).resolve_left hx
    · intro x hx hx1
      exact (hC _ _).2 ⟨hx, fun h => hx1 (compl_eq_bot.1 h)⟩

/-- Under (GIA) and (C6) there is no non-empty abstractive set (in any Boolean algebra). -/
theorem no_nonempty_abstractive (h : IsContact C) (hG : GenInterpolation C) (h6 : Coherence C)
    {A : Set B} (hA : IsAbstractive C A) : ¬ A.Nonempty := by
  rintro ⟨a, ha⟩
  obtain ⟨h0, h1, h2⟩ := hA
  have key : ∀ c ∈ A, c = ⊤ → ∃ b ∈ A, b ≠ ⊤ := by
    intro c hc hct
    by_contra hn
    push Not at hn
    exact h2 ⟨c, fun hb => h0 (hb ▸ hc), fun y hy => by rw [hn y hy]; exact le_top⟩
  obtain ⟨b, hb, hbt⟩ : ∃ b ∈ A, b ≠ ⊤ := by
    by_cases hat : a = ⊤
    · exact key a ha hat
    · exact ⟨a, ha, hat⟩
  refine h2 ⟨b, fun hb0 => h0 (hb0 ▸ hb), fun y hy => ?_⟩
  rcases h1 b hb y hy with h3 | h3 | h3
  · exact h3.le
  · exact h3.le h
  · rcases wb_trivial h hG h6 h3 with h4 | h4
    · exact absurd (h4 ▸ hy) h0
    · exact absurd h4 hbt

/-- Under (GIA) and (C6) a non-trivial algebra has no abstractive set at all. -/
theorem no_abstractive [Nontrivial B] (h : IsContact C) (hG : GenInterpolation C)
    (h6 : Coherence C) (A : Set B) : ¬ IsAbstractive C A := by
  intro hA
  refine no_nonempty_abstractive h hG h6 hA ?_
  by_contra hn
  exact hA.2.2 ⟨⊤, top_ne_bot, fun y hy => absurd ⟨y, hy⟩ hn⟩

end

/-- The negative answer to Problem 6. -/
theorem solution : ¬ Statement.{u} := by
  rintro ⟨B, _, _, C, h, hG, h6, A, hA⟩
  exact no_abstractive h hG h6 A hA.1


/-- Reviewer's robustness check. Axiom (A) weakened to "no member of `A` lies below all members"
(the only consequence of (A) that the paper uses), `A` non-empty, (C0) and (C4) not used,
the one-element algebra allowed: still impossible under (GIA) and (C6). -/
theorem robust {B : Type*} [BooleanAlgebra B] {C : B → B → Prop}
    (c1 : ∀ x y, x ≤ y → x ≠ ⊥ → C x y) (c2 : ∀ x y, C x y → C y x)
    (c3 : ∀ x y, x ≤ y → ∀ z, C z x → C z y)
    (hG : GenInterpolation C) (h6 : Coherence C) {A : Set B} (hne : A.Nonempty)
    (h0 : ⊥ ∉ A) (h1 : WBChain C A) (h2 : ¬ ∃ x ∈ A, ∀ y ∈ A, x ≤ y) : False := by
  have le : ∀ x y, WB C x y → x ≤ y := by
    intro x y hw
    by_contra hn
    have h1 : x ⊓ yᶜ ≠ ⊥ := fun h0 => hn (by rwa [← sdiff_eq, sdiff_eq_bot_iff] at h0)
    exact hw (c2 _ _ (c3 _ _ inf_le_left _ (c2 _ _ (c1 _ _ inf_le_right h1))))
  have triv : ∀ x y, WB C x y → x = ⊥ ∨ y = ⊤ := by
    intro x y hw
    obtain ⟨z, hxz, hz⟩ := hG x {y | WB C x y} (fun _ hy => hy)
    by_cases h0 : z = ⊥
    · exact Or.inl (le_bot_iff.1 (h0 ▸ le _ _ hxz))
    by_cases h1 : z = ⊤
    · exact Or.inr (top_le_iff.1 (h1 ▸ le _ _ (hz y hw)))
    exact absurd (h6 z h0 h1) (hz z hxz)
  obtain ⟨b, hb, hbt⟩ : ∃ b ∈ A, b ≠ ⊤ := by
    by_contra hn
    push Not at hn
    obtain ⟨a, ha⟩ := hne
    exact h2 ⟨a, ha, fun y hy => by rw [hn a ha, hn y hy]⟩
  refine h2 ⟨b, hb, fun y hy => ?_⟩
  rcases h1 b hb y hy with h3 | h3 | h3
  · exact h3.le
  · exact le _ _ h3
  · rcases triv _ _ h3 with h4 | h4
    · exact absurd (h4 ▸ hy) h0
    · exact absurd h4 hbt

/-- Without `Nontrivial`, the one-element algebra with the empty relation would make the
statement true, through the empty set. -/
theorem one_element : IsContact (fun _ _ : PUnit => False) ∧
    GenInterpolation (fun _ _ : PUnit => False) ∧ Coherence (fun _ _ : PUnit => False) ∧
    IsWRep (fun _ _ : PUnit => False) (∅ : Set PUnit) := by
  refine ⟨⟨by simp, fun x _ _ h => h rfl, by simp, by simp, by simp⟩,
    fun x Y _ => ⟨x, by simp [WB], by simp [WB]⟩, fun x h => absurd rfl h, ⟨by simp, ?_, ?_⟩, ?_⟩
  · intro u hu; simp at hu
  · rintro ⟨x, hx, _⟩; exact hx rfl
  · rintro D ⟨h0, _⟩ _ d hd; exact absurd hd h0

end Swarm
#print axioms Swarm.robust
#print axioms Swarm.one_element
