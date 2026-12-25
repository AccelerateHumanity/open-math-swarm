import Mathlib
set_option linter.unusedSectionVars false
namespace Swarm
/-! ### Posets and their flips (Sections 2-5 of the paper) -/

section Posets
open Relation
variable {V : Type*}

/-- `y` covers `x` in the partial order `L`. -/
def Cov (L : PartialOrder V) (x y : V) : Prop :=
  L.le x y ∧ x ≠ y ∧ ∀ z, L.le x z → L.le z y → z = x ∨ z = y

/-- `z` is the least element of `L`. -/
def IsLeastElt (L : PartialOrder V) (z : V) : Prop := ∀ x, L.le z x

/-- `z` is the greatest element of `L`. -/
def IsGreatestElt (L : PartialOrder V) (z : V) : Prop := ∀ x, L.le x z

/-- The partial order `L` is a lattice. -/
def IsLatticeOrder (L : PartialOrder V) : Prop :=
  ∀ x y, (∃ j, L.le x j ∧ L.le y j ∧ ∀ u, L.le x u → L.le y u → L.le j u) ∧
    ∃ m, L.le m x ∧ L.le m y ∧ ∀ u, L.le u x → L.le u y → L.le u m

/-- `(A, V \ A)` is a flip pair (Definition 3.1): no `x ∈ A`, `y ∉ A` satisfy `x ≥ y`. -/
def IsFlipPair (L : PartialOrder V) (A : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∉ A, ¬ L.le y x

/-- The relation `≺_{L'}` of Definition 3.2: covers inside `A` and inside `B = V \ A` are kept,
covers between `A` and `B` are reversed. -/
def FlipCov (L : PartialOrder V) (A : Set V) (x y : V) : Prop :=
  (x ∈ A ∧ y ∈ A ∧ Cov L x y) ∨ (x ∉ A ∧ y ∉ A ∧ Cov L x y) ∨ (x ∉ A ∧ y ∈ A ∧ Cov L y x)

/-- `L'` is the flip of `L` by the flip pair `(A, V \ A)` (Definition 3.2). -/
def IsFlipBy (L : PartialOrder V) (A : Set V) (L' : PartialOrder V) : Prop :=
  IsFlipPair L A ∧ ∀ x y, L'.le x y ↔ ReflTransGen (FlipCov L A) x y

/-- `L'` is a flip of `L`. -/
def IsFlip (L L' : PartialOrder V) : Prop := ∃ A, IsFlipBy L A L'

/-- A mutation is a flip between lattices (Definition 3.11). -/
def IsMutation (L L' : PartialOrder V) : Prop :=
  IsLatticeOrder L ∧ IsLatticeOrder L' ∧ IsFlip L L'

/-- `a` is an atom of `L`. -/
def IsAtomOf (L : PartialOrder V) (a : V) : Prop := ∃ z, IsLeastElt L z ∧ Cov L z a

/-- `a` is a coatom of `L`. -/
def IsCoatomOf (L : PartialOrder V) (a : V) : Prop := ∃ z, IsGreatestElt L z ∧ Cov L a z

/-- `(a, a')` is an AC-correspondence (Definition 3.16): `L` is the disjoint union of
`{x | a ≤ x}` and `{x | x ≤ a'}`. -/
def IsAC (L : PartialOrder V) (a a' : V) : Prop :=
  IsAtomOf L a ∧ IsCoatomOf L a' ∧ ∀ x, L.le x a' ↔ ¬ L.le a x

/-- Locally mutable lattices (Definition 5.1). -/
def LocallyMutable (L : PartialOrder V) : Prop :=
  IsLatticeOrder L ∧
  (∀ a, IsAtomOf L a → ∃ a', IsAC L a a') ∧
  (∀ a', IsCoatomOf L a' → ∃ a, IsAC L a a') ∧
  (∀ a a', IsAC L a a' → ∃ L', IsFlipBy L {x | L.le x a'} L' ∧ IsLatticeOrder L')

/-- Mutable lattices (Definition 5.2). -/
def Mutable (L : PartialOrder V) : Prop :=
  IsLatticeOrder L ∧ ∀ L', ReflTransGen IsMutation L L' → LocallyMutable L'

/-- `CovPath R x y k`: there is a covering path from `x` to `y` with exactly `k` descending
steps (Definition 2.5); `R` is the cover relation. -/
inductive CovPath (R : V → V → Prop) (x : V) : V → ℕ → Prop
  | refl : CovPath R x x 0
  | up {y z : V} {k : ℕ} : CovPath R x y k → R y z → CovPath R x z k
  | down {y z : V} {k : ℕ} : CovPath R x y k → R z y → CovPath R x z (k + 1)

/-- `d(x, y)`: the minimum number of descending covers in a covering path from `x` to `y`
(Section 4, Remark 4.3). -/
noncomputable def dist (L : PartialOrder V) (x y : V) : ℕ := sInf {k | CovPath (Cov L) x y k}

/-- `D(x, y, z) = d(x, y) + d(y, z) - d(x, z)` (Definition 4.8). -/
noncomputable def DD (L : PartialOrder V) (x y z : V) : ℤ :=
  (dist L x y : ℤ) + dist L y z - dist L x z

/-- `u` has the property that defines `u(x)` in Proposition 5.13 (1):
`D(x, y, u) = 0` for all `y`. -/
def IsU (L : PartialOrder V) (x u : V) : Prop := ∀ y, DD L x y u = 0

end Posets
section abstract
open Relation
variable {S : Type*}

/-- `R` and `R'` orient the same graph and differ by the potential `h` -/
def Pot (R R' : S → S → Prop) (h : S → ℤ) : Prop :=
  (∀ a b, R a b → (R' a b ∧ h a = h b) ∨ (R' b a ∧ h a = h b + 1)) ∧
  (∀ a b, R' a b → (R a b ∧ h a = h b) ∨ (R b a ∧ h b = h a + 1))

lemma Pot.symm {R R' : S → S → Prop} {h : S → ℤ} (H : Pot R R' h) : Pot R' R (fun a => - h a) := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · rcases H.2 a b hab with h | h
    · exact Or.inl ⟨h.1, by have := h.2; simp only; omega⟩
    · exact Or.inr ⟨h.1, by have := h.2; simp only; omega⟩
  · rcases H.1 a b hab with h | h
    · exact Or.inl ⟨h.1, by have := h.2; simp only; omega⟩
    · exact Or.inr ⟨h.1, by have := h.2; simp only; omega⟩

/-- acyclic relation: it is contained in a partial order -/
def Acy (R : S → S → Prop) : Prop := ∀ a b, R a b → ¬ ReflTransGen R b a

lemma cov_acy (L : PartialOrder S) : Acy (Cov L) := by
  have h : ∀ a b, ReflTransGen (Cov L) a b → L.le a b := by
    intro a b h
    induction h with
    | refl => exact L.le_refl _
    | tail _ h ih => exact L.le_trans _ _ _ ih h.1
  intro a b hab hba
  exact hab.2.1 (L.le_antisymm _ _ hab.1 (h _ _ hba))

lemma Pot.trans' {R R' R'' : S → S → Prop} {h h' : S → ℤ}
    (H : Pot R R' h) (H' : Pot R' R'' h') : Pot R R'' (fun a => h a + h' a) := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · rcases H.1 a b hab with ⟨g, e⟩ | ⟨g, e⟩
    · rcases H'.1 _ _ g with ⟨g', e'⟩ | ⟨g', e'⟩
      · exact Or.inl ⟨g', by simp only; omega⟩
      · exact Or.inr ⟨g', by simp only; omega⟩
    · rcases H'.1 _ _ g with ⟨g', e'⟩ | ⟨g', e'⟩
      · exact Or.inr ⟨g', by simp only; omega⟩
      · exact Or.inl ⟨g', by simp only; omega⟩
  · rcases H'.2 a b hab with ⟨g, e⟩ | ⟨g, e⟩
    · rcases H.2 _ _ g with ⟨g', e'⟩ | ⟨g', e'⟩
      · exact Or.inl ⟨g', by simp only; omega⟩
      · exact Or.inr ⟨g', by simp only; omega⟩
    · rcases H.2 _ _ g with ⟨g', e'⟩ | ⟨g', e'⟩
      · exact Or.inr ⟨g', by simp only; omega⟩
      · exact Or.inl ⟨g', by simp only; omega⟩

/-- shape of the relation generated by the covers of a flip (Lemma 3.4) -/
lemma flip_rtg (L : PartialOrder S) (A : Set S) {a b : S}
    (h : ReflTransGen (FlipCov L A) a b) :
    (a ∈ A ∧ b ∈ A ∧ L.le a b) ∨ (a ∉ A ∧ b ∉ A ∧ L.le a b) ∨
    (a ∉ A ∧ b ∈ A ∧ ∃ u v, L.le a u ∧ Cov L v u ∧ L.le v b) := by
  induction h with
  | refl =>
    by_cases h : a ∈ A
    · exact Or.inl ⟨h, h, L.le_refl _⟩
    · exact Or.inr (Or.inl ⟨h, h, L.le_refl _⟩)
  | tail _ hs ih =>
    rename_i y z _
    rcases ih with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, u, v, h3, h4, h5⟩ <;>
      rcases hs with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
    · exact Or.inl ⟨h1, g2, L.le_trans _ _ _ h3 g3.1⟩
    · exact absurd h2 g1
    · exact absurd h2 g1
    · exact absurd g1 h2
    · exact Or.inr (Or.inl ⟨h1, g2, L.le_trans _ _ _ h3 g3.1⟩)
    · exact Or.inr (Or.inr ⟨h1, g2, y, z, h3, g3, L.le_refl _⟩)
    · exact Or.inr (Or.inr ⟨h1, g2, u, v, h3, h4, L.le_trans _ _ _ h5 g3.1⟩)
    · exact absurd h2 g1
    · exact absurd h2 g1

/-- Lemma 3.4 (4): the covers of a flip -/
lemma cov_flip {L L' : PartialOrder S} {A : Set S} (h : IsFlipBy L A L') (a b : S) :
    Cov L' a b ↔ FlipCov L A a b := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h.2] at h1
    rcases ReflTransGen.cases_head h1 with h4 | ⟨c, h4, h5⟩
    · exact absurd h4 h2
    · have h6 : c ≠ a := by
        rintro rfl
        rcases h4 with h4 | h4 | h4
        · exact h4.2.2.2.1 rfl
        · exact h4.2.2.2.1 rfl
        · exact h4.1 h4.2.1
      have := (h3 c ((h.2 _ _).2 (ReflTransGen.single h4)) ((h.2 _ _).2 h5)).resolve_left h6
      exact this ▸ h4
  · intro hab
    refine ⟨(h.2 _ _).2 (ReflTransGen.single hab), ?_, fun z h1 h2 => ?_⟩
    · rintro rfl
      rcases hab with h4 | h4 | h4
      · exact h4.2.2.2.1 rfl
      · exact h4.2.2.2.1 rfl
      · exact h4.1 h4.2.1
    · rw [h.2] at h1 h2
      have f1 := flip_rtg L A h1
      have f2 := flip_rtg L A h2
      rcases hab with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · rcases f1 with f1 | f1 | f1
        · rcases f2 with f2 | f2 | f2
          · exact hc.2.2 z f1.2.2 f2.2.2
          · exact absurd hb f2.2.1
          · exact absurd f1.2.1 f2.1
        · exact absurd ha f1.1
        · exact absurd ha f1.1
      · rcases f1 with f1 | f1 | f1
        · exact absurd f1.1 ha
        · rcases f2 with f2 | f2 | f2
          · exact absurd f2.2.1 hb
          · exact hc.2.2 z f1.2.2 f2.2.2
          · exact absurd f2.2.1 hb
        · rcases f2 with f2 | f2 | f2
          · exact absurd f2.2.1 hb
          · exact absurd f1.2.1 f2.1
          · exact absurd f2.2.1 hb
      · -- `b` is covered by `a` in `L`, `a ∉ A`, `b ∈ A`
        rcases f1 with f1 | f1 | ⟨-, hz, u, v, g1, g2, g3⟩
        · exact absurd f1.1 ha
        · left
          rcases f2 with f2 | f2 | ⟨-, -, u, v, g1, g2, g3⟩
          · exact absurd f2.1 f1.2.1
          · exact absurd hb f2.2.1
          · have k1 : L.le v a := L.le_trans _ _ _ g3 hc.1
            have k2 : L.le a u := L.le_trans _ _ _ f1.2.2 g1
            rcases g2.2.2 a k1 k2 with k | k
            · exact absurd (L.le_antisymm _ _ hc.1 (k ▸ g3)) hc.2.1
            · exact L.le_antisymm _ _ (k ▸ g1) f1.2.2
        · right
          rcases f2 with f2 | f2 | f2
          · have k1 : L.le v b := L.le_trans _ _ _ g3 f2.2.2
            have k2 : L.le b u := L.le_trans _ _ _ hc.1 g1
            rcases g2.2.2 b k1 k2 with k | k
            · exact L.le_antisymm _ _ f2.2.2 (k ▸ g3)
            · exact absurd (L.le_antisymm _ _ hc.1 (k ▸ g1)) hc.2.1
          · exact absurd hb f2.2.1
          · exact absurd hz f2.1

lemma flip_pot {L L' : PartialOrder S} (h : IsFlip L L') : ∃ f, Pot (Cov L) (Cov L') f := by
  classical
  obtain ⟨A, h⟩ := h
  refine ⟨fun a => if a ∈ A then 1 else 0, fun a b hab => ?_, fun a b hab => ?_⟩
  · by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exact Or.inl ⟨(cov_flip h _ _).2 (Or.inl ⟨ha, hb, hab⟩), by simp [ha, hb]⟩
    · exact Or.inr ⟨(cov_flip h _ _).2 (Or.inr (Or.inr ⟨hb, ha, hab⟩)), by simp [ha, hb]⟩
    · exact absurd hab.1 (h.1 _ hb _ ha)
    · exact Or.inl ⟨(cov_flip h _ _).2 (Or.inr (Or.inl ⟨ha, hb, hab⟩)), by simp [ha, hb]⟩
  · rcases (cov_flip h _ _).1 hab with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl ⟨hc, by simp [ha, hb]⟩
    · exact Or.inl ⟨hc, by simp [ha, hb]⟩
    · exact Or.inr ⟨hc, by simp [ha, hb]⟩

lemma flips_pot {L L' : PartialOrder S} (h : ReflTransGen IsFlip L L') :
    ∃ f, Pot (Cov L) (Cov L') f := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun a b h => Or.inl ⟨h, rfl⟩, fun a b h => Or.inl ⟨h, rfl⟩⟩
  | tail _ h ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := flip_pot h
    exact ⟨_, hf.trans' hg⟩

lemma Pot.path {R R' : S → S → Prop} {h : S → ℤ} (H : Pot R R' h) {a b : S} {k : ℕ}
    (hp : CovPath R a b k) : ∃ k' : ℕ, CovPath R' a b k' ∧ (k' : ℤ) = k + h a - h b := by
  induction hp with
  | refl => exact ⟨0, CovPath.refl, by simp⟩
  | up _ hs ih =>
    obtain ⟨k', h1, h2⟩ := ih
    rcases H.1 _ _ hs with ⟨g, e⟩ | ⟨g, e⟩
    · exact ⟨k', h1.up g, by omega⟩
    · exact ⟨k' + 1, h1.down g, by push_cast; omega⟩
  | down _ hs ih =>
    obtain ⟨k', h1, h2⟩ := ih
    rcases H.1 _ _ hs with ⟨g, e⟩ | ⟨g, e⟩
    · exact ⟨k' + 1, h1.down g, by push_cast; omega⟩
    · exact ⟨k', h1.up g, by push_cast; omega⟩

lemma path_zero {R : S → S → Prop} {a b : S} : CovPath R a b 0 ↔ ReflTransGen R a b := by
  constructor
  · intro h
    generalize hk : 0 = k at h
    induction h with
    | refl => exact ReflTransGen.refl
    | up _ hs ih => exact (ih hk).tail hs
    | down _ hs ih => cases hk
  · intro h
    induction h with
    | refl => exact CovPath.refl
    | tail _ hs ih => exact ih.up hs

lemma path_back {R : S → S → Prop} {a b : S} (h : ReflTransGen R a b) : ∃ k, CovPath R b a k := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, CovPath.refl⟩
  | head hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, hk.down hs⟩

lemma acy_of_pot (L : PartialOrder S) {R : S → S → Prop} {h : S → ℤ} (H : Pot (Cov L) R h) :
    Acy R := by
  have st : ∀ a b, R a b → (L.le a b ∧ a ≠ b ∧ h a = h b) ∨ h a < h b := by
    intro a b hab
    rcases H.2 a b hab with ⟨g, e⟩ | ⟨g, e⟩
    · exact Or.inl ⟨g.1, g.2.1, e⟩
    · exact Or.inr (by omega)
  have tr : ∀ a b, ReflTransGen R a b → (L.le a b ∧ h a = h b) ∨ h a < h b := by
    intro a b hab
    induction hab with
    | refl => exact Or.inl ⟨L.le_refl _, rfl⟩
    | tail _ hs ih =>
      rcases ih with ih | ih <;> rcases st _ _ hs with g | g
      · exact Or.inl ⟨L.le_trans _ _ _ ih.1 g.1, ih.2.trans g.2.2⟩
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  intro a b hab hba
  rcases st _ _ hab with g | g <;> rcases tr _ _ hba with g' | g'
  · exact g.2.1 (L.le_antisymm _ _ g.1 g'.1)
  · omega
  · omega
  · omega

lemma Acy.wf [Finite S] {R : S → S → Prop} (h : Acy R) : WellFounded (TransGen R) := by
  have : IsTrans S (TransGen R) := ⟨fun _ _ _ => TransGen.trans⟩
  have : Std.Irrefl (TransGen R) := ⟨fun a ha => by
    obtain ⟨b, h1, h2⟩ := TransGen.head'_iff.1 ha
    exact h a b h1 h2⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

lemma Acy.wf' [Finite S] {R : S → S → Prop} (h : Acy R) :
    WellFounded (fun a b => TransGen R b a) := by
  have : IsTrans S (fun a b => TransGen R b a) := ⟨fun _ _ _ h1 h2 => TransGen.trans h2 h1⟩
  have : Std.Irrefl (fun a b => TransGen R b a) := ⟨fun a ha => by
    obtain ⟨b, h1, h2⟩ := TransGen.head'_iff.1 ha
    exact h a b h1 h2⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem abstract_main [Finite S] (L0 L : PartialOrder S) (O : S → S → S → Prop) (T0 : S)
    (P : S → S → Prop) (h0 : ∀ a b, Cov L0 a b ↔ O T0 a b)
    (step : ∀ T T', O T0 T T' → ∃ h, Pot (O T) (O T') h)
    (src : ∀ T t, t ≠ T → ∃ t', O T t' t)
    (snk : ∀ T, ∃ u, P T u ∧ ∀ t, t ≠ u → ∃ t', O T t t')
    (hL : ReflTransGen IsFlip L0 L) (x : S) :
    ∃ u, IsU L x u ∧ (∀ u', IsU L x u' → u' = u) ∧ P x u := by
  have h0' : Cov L0 = O T0 := by funext a b; exact propext (h0 a b)
  have reach : ∀ T, ∃ h, Pot (Cov L0) (O T) h := by
    intro T
    induction T using (cov_acy L0).wf.induction with
    | _ T ih =>
      by_cases hT : T = T0
      · subst hT
        rw [h0']
        exact ⟨fun _ => 0, fun a b h => Or.inl ⟨h, rfl⟩, fun a b h => Or.inl ⟨h, rfl⟩⟩
      · obtain ⟨T', hT'⟩ := src T0 T hT
        obtain ⟨f, hf⟩ := ih T' (TransGen.single ((h0 _ _).2 hT'))
        obtain ⟨g, hg⟩ := step _ _ hT'
        exact ⟨_, hf.trans' hg⟩
  obtain ⟨f, hf⟩ := reach x
  have acy := acy_of_pot L0 hf
  obtain ⟨g, hg⟩ := flips_pot hL
  obtain ⟨h, hh⟩ : ∃ h, Pot (Cov L) (O x) h := ⟨_, hg.symm.trans' hf⟩
  have low : ∀ t, ReflTransGen (O x) x t := by
    intro t
    induction t using acy.wf.induction with
    | _ t ih =>
      by_cases ht : t = x
      · subst ht; exact ReflTransGen.refl
      · obtain ⟨t', ht'⟩ := src x t ht
        exact (ih t' (TransGen.single ht')).tail ht'
  obtain ⟨u, hPu, hu⟩ := snk x
  have high : ∀ t, ReflTransGen (O x) t u := by
    intro t
    induction t using acy.wf'.induction with
    | _ t ih =>
      by_cases ht : t = u
      · subst ht; exact ReflTransGen.refl
      · obtain ⟨t', ht'⟩ := hu t ht
        exact ReflTransGen.head ht' (ih t' (TransGen.single ht'))
  -- the function `d` of `L` along ascending paths of `O x`
  have hd : ∀ a b, ReflTransGen (O x) a b → (dist L a b : ℤ) = h b - h a := by
    intro a b hab
    obtain ⟨k, hk, e⟩ := hh.symm.path (path_zero.2 hab)
    have h1 : dist L a b ≤ k := Nat.sInf_le hk
    have h2 : CovPath (Cov L) a b (dist L a b) := Nat.sInf_mem (s := {k | CovPath (Cov L) a b k}) ⟨k, hk⟩
    obtain ⟨k', -, e'⟩ := hh.path h2
    simp only [Nat.cast_zero] at e
    omega
  refine ⟨u, fun y => ?_, fun u' hu' => ?_, hPu⟩
  · unfold DD
    rw [hd _ _ (low y), hd _ _ (high y), hd _ _ (low u)]; ring
  · have h1 := hu' u
    unfold DD at h1
    rw [hd _ _ (low u), hd _ _ (low u')] at h1
    obtain ⟨k, hk⟩ := path_back (high u')
    obtain ⟨k1, hk1, -⟩ := hh.symm.path hk
    have h2 : CovPath (Cov L) u u' (dist L u u') :=
      Nat.sInf_mem (s := {k | CovPath (Cov L) u u' k}) ⟨k1, hk1⟩
    obtain ⟨k', h3, e'⟩ := hh.path h2
    have : k' = 0 := by omega
    subst this
    have h4 := path_zero.1 h3
    rcases ReflTransGen.cases_head h4 with h5 | ⟨c, h5, h6⟩
    · exact h5.symm
    · exact absurd (h6.trans (high u')) (acy _ _ h5)

end abstract
end Swarm
