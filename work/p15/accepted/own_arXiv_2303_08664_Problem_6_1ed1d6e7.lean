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

/-- The algebra of finite and cofinite sets of natural numbers. -/
def FinCofin : BooleanSubalgebra (Set ℕ) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    rintro s hs t ht
    simp only [Set.mem_ofPred_eq, Set.compl_union] at *
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact Or.inl (hs.union ht)
      · exact Or.inr (ht.subset Set.inter_subset_right)
    · exact Or.inr (hs.subset Set.inter_subset_left)
  infClosed' := by
    rintro s hs t ht
    simp only [Set.mem_ofPred_eq, Set.compl_inter] at *
    rcases hs with hs | hs
    · exact Or.inl (hs.subset Set.inter_subset_left)
    · rcases ht with ht | ht
      · exact Or.inl (ht.subset Set.inter_subset_right)
      · exact Or.inr (hs.union ht)
  compl_mem' := by
    intro s hs
    simp only [Set.mem_ofPred_eq, compl_compl] at *
    exact hs.symm
  bot_mem' := Or.inl Set.finite_empty

/-- (C6) cannot be dropped: the finite-cofinite algebra with overlap as contact satisfies (GIA)
and has a W-representative. -/
theorem gia_with_wrep : ∃ (B : Type) (_ : BooleanAlgebra B) (_ : Nontrivial B)
    (C : B → B → Prop), IsContact C ∧ GenInterpolation C ∧ (∀ x y, C x y ↔ x ⊓ y ≠ ⊥) ∧
      ∃ A : Set B, IsWRep C A := by
  let C : FinCofin → FinCofin → Prop := fun x y => x ⊓ y ≠ ⊥
  have hW : ∀ x y : FinCofin, WB C x y ↔ x ≤ y := by
    intro x y
    simp only [WB, C, not_not, ← sdiff_eq, sdiff_eq_bot_iff]
  have hc : IsContact C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp [C]
    · intro x y hxy hx; simpa [C, inf_eq_left.2 hxy] using hx
    · intro x y h; simpa [C, inf_comm] using h
    · intro x y hxy z h h0
      exact h (le_bot_iff.1 (h0 ▸ inf_le_inf_left z hxy))
    · intro x y z h
      by_contra hn
      simp only [C, not_or, not_not] at hn
      exact h (by rw [inf_sup_left, hn.1, hn.2, sup_bot_eq])
  let t : ℕ → FinCofin := fun n => ⟨Set.Ici n, Or.inr (by
    rw [Set.compl_Ici]; exact Set.finite_Iio n)⟩
  have hle : ∀ x y : FinCofin, x ≤ y ↔ (x : Set ℕ) ⊆ y := fun _ _ => Iff.rfl
  have hbot : ∀ x : FinCofin, x = ⊥ ↔ (x : Set ℕ) = ∅ := by
    intro x
    constructor
    · rintro rfl; rfl
    · intro h; exact Subtype.ext h
  have hnt : Nontrivial FinCofin := ⟨⟨t 0, ⊥, fun h => by
    have h1 := (hbot _).1 h
    have : (0 : ℕ) ∈ ((t 0 : FinCofin) : Set ℕ) := Set.mem_Ici.2 le_rfl
    rw [h1] at this
    exact this⟩⟩
  refine ⟨FinCofin, inferInstance, hnt, C, hc, ?_, fun _ _ => Iff.rfl, Set.range t, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x Y hY
    exact ⟨x, (hW _ _).2 le_rfl, hY⟩
  · rintro ⟨n, hn⟩
    have h1 := (hbot _).1 hn
    have : n ∈ ((t n : FinCofin) : Set ℕ) := Set.mem_Ici.2 le_rfl
    rw [h1] at this
    exact this
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases le_total m n with h | h
    · exact Or.inr (Or.inr ((hW _ _).2 (Set.Ici_subset_Ici.2 h)))
    · exact Or.inr (Or.inl ((hW _ _).2 (Set.Ici_subset_Ici.2 h)))
  · rintro ⟨x, hx, hl⟩
    refine hx ((hbot x).2 (Set.eq_empty_iff_forall_notMem.2 fun k hk => ?_))
    have : k + 1 ≤ k := hl (t (k + 1)) ⟨_, rfl⟩ hk
    omega
  · rintro D ⟨h0, h1, _⟩ hcov d hd
    have hcof : (d : Set ℕ)ᶜ.Finite := by
      rcases d.2 with hf | hf
      · exfalso
        obtain ⟨n, hn⟩ := hf.bddAbove
        obtain ⟨e, he, het⟩ := hcov (t (n + 1)) ⟨_, rfl⟩
        have hcomp : e ≤ d ∨ d ≤ e := by
          rcases h1 e he d hd with h | h | h
          · exact Or.inl h.le
          · exact Or.inl ((hW _ _).1 h)
          · exact Or.inr ((hW _ _).1 h)
        have hdis : ∀ k, k ∈ (d : Set ℕ) → k ∈ (e : Set ℕ) → False := by
          intro k hk hk'
          have h2 : k ≤ n := hn hk
          have h3 : n + 1 ≤ k := het hk'
          omega
        rcases hcomp with h | h
        · have : e = ⊥ := (hbot e).2 (Set.eq_empty_iff_forall_notMem.2
            fun k hk => hdis k (h hk) hk)
          exact h0 (this ▸ he)
        · have : d = ⊥ := (hbot d).2 (Set.eq_empty_iff_forall_notMem.2
            fun k hk => hdis k hk (h hk))
          exact h0 (this ▸ hd)
      · exact hf
    obtain ⟨n, hn⟩ := hcof.bddAbove
    refine ⟨t (n + 1), ⟨_, rfl⟩, fun k hk => ?_⟩
    by_contra hk'
    have h2 : k ≤ n := hn hk'
    have h3 : n + 1 ≤ k := hk
    omega

end Swarm
