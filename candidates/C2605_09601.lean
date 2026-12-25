import Mathlib

namespace Swarm

open Relation

variable {α : Type}

/-- `x` is covered by `y` in the partial order `P` (written `x ≺ y` in the paper). -/
def Cov (P : PartialOrder α) (x y : α) : Prop := @CovBy α P.toLT x y

/-- Definition 3.1: `(A, B)` is a flip pair of `P`: `A` and `B` partition the poset and
no `x ∈ A`, `y ∈ B` satisfy `x ≥ y`. -/
def IsFlipPair (P : PartialOrder α) (A B : Set α) : Prop :=
  A ∪ B = Set.univ ∧ A ∩ B = ∅ ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ P.le y x

/-- Definition 3.2: the relation `x ≺_{L'} y`: the covers of `P` inside `A` and inside `B`,
and the covers between `A` and `B` reversed. -/
def FlipCov (P : PartialOrder α) (A B : Set α) (x y : α) : Prop :=
  (x ∈ A ∧ y ∈ A ∧ Cov P x y) ∨ (x ∈ B ∧ y ∈ B ∧ Cov P x y) ∨ (x ∈ B ∧ y ∈ A ∧ Cov P y x)

/-- Inside `A` the flipped relation agrees with the old one, and one cannot leave `A`. -/
lemma flip_of_mem_A {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : ReflTransGen (FlipCov P A B) x y) (hx : x ∈ A) : y ∈ A ∧ P.le x y := by
  have hd : ∀ t, t ∈ A → t ∈ B → False := fun t h1 h2 => by
    have : t ∈ A ∩ B := ⟨h1, h2⟩
    rw [h.2.1] at this; exact this
  induction hxy with
  | refl => exact ⟨hx, P.le_refl x⟩
  | tail _ hs ih =>
    rcases hs with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact ⟨h2, P.le_trans _ _ _ ih.2 (@CovBy.le α P.toPreorder _ _ h3)⟩
    · exact (hd _ ih.1 h1).elim
    · exact (hd _ ih.1 h1).elim

/-- Inside `B` the flipped relation agrees with the old one, and one cannot enter `B`. -/
lemma flip_of_mem_B {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : ReflTransGen (FlipCov P A B) x y) (hy : y ∈ B) : x ∈ B ∧ P.le x y := by
  have hd : ∀ t, t ∈ A → t ∈ B → False := fun t h1 h2 => by
    have : t ∈ A ∩ B := ⟨h1, h2⟩
    rw [h.2.1] at this; exact this
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact ⟨hy, P.le_refl y⟩
  | head hs _ ih =>
    rcases hs with ⟨_, h1, _⟩ | ⟨h2, _, h3⟩ | ⟨_, h1, _⟩
    · exact (hd _ h1 ih.1).elim
    · exact ⟨h2, P.le_trans _ _ _ (@CovBy.le α P.toPreorder _ _ h3) ih.2⟩
    · exact (hd _ h1 ih.1).elim

/-- Definition 3.2: the flip `μ_(A,B)(P)` of the partial order `P` by the flip pair `(A, B)`:
`x ≤ y` iff there is a chain `x = x₀ ≺_{L'} x₁ ≺_{L'} ⋯ ≺_{L'} xₙ = y`. -/
@[instance_reducible] def flip (P : PartialOrder α) (A B : Set α) (h : IsFlipPair P A B) : PartialOrder α where
  le := ReflTransGen (FlipCov P A B)
  lt x y := ReflTransGen (FlipCov P A B) x y ∧ ¬ ReflTransGen (FlipCov P A B) y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    have hx : x ∈ A ∪ B := by rw [h.1]; trivial
    rcases hx with hx | hx
    · have h1 := flip_of_mem_A h hxy hx
      exact P.le_antisymm _ _ h1.2 (flip_of_mem_A h hyx h1.1).2
    · have h1 := flip_of_mem_B h hyx hx
      exact P.le_antisymm _ _ (flip_of_mem_B h hxy h1.1).2 h1.2

/-- The partial order `P` is a lattice: every two elements have a join and a meet. -/
def IsLat (P : PartialOrder α) : Prop :=
  ∀ x y : α, (∃ s, @IsLUB α P.toLE {x, y} s) ∧ (∃ i, @IsGLB α P.toLE {x, y} i)

/-- `a` is an atom of `P`: it covers the least element. -/
def IsAtomOf (P : PartialOrder α) (a : α) : Prop := ∃ z, (∀ x, P.le z x) ∧ Cov P z a

/-- `a'` is a coatom of `P`: it is covered by the greatest element. -/
def IsCoatomOf (P : PartialOrder α) (a' : α) : Prop := ∃ t, (∀ x, P.le x t) ∧ Cov P a' t

/-- Definition 3.16: `(a, a')` is an AC-correspondence: `a` is an atom, `a'` is a coatom, and the
poset is the disjoint union of `{x | x ≤ a'}` and `{x | a ≤ x}`. -/
def ACCorr (P : PartialOrder α) (a a' : α) : Prop :=
  IsAtomOf P a ∧ IsCoatomOf P a' ∧
    {x | P.le x a'} ∪ {x | P.le a x} = Set.univ ∧ {x | P.le x a'} ∩ {x | P.le a x} = ∅

/-- Lemma 3.17: an AC-correspondence gives a flip pair. -/
lemma ACCorr.flipPair {P : PartialOrder α} {a a' : α} (h : ACCorr P a a') :
    IsFlipPair P {x | P.le x a'} {x | P.le a x} := by
  refine ⟨h.2.2.1, h.2.2.2, fun x hx y hy hyx => ?_⟩
  have : x ∈ {x | P.le x a'} ∩ {x | P.le a x} := ⟨hx, P.le_trans _ _ _ hy hyx⟩
  rw [h.2.2.2] at this; exact this

/-- Definition 5.1: `P` is a locally mutable lattice: every atom `a` has a coatom `a'` and every
coatom `a'` has an atom `a` such that `(a, a')` is an AC-correspondence, and the flip of every
AC-correspondence is a mutation, that is, gives a lattice again. -/
def LocallyMutable (P : PartialOrder α) : Prop :=
  IsLat P ∧ (∀ a, IsAtomOf P a → ∃ a', ACCorr P a a') ∧
    (∀ a', IsCoatomOf P a' → ∃ a, ACCorr P a a') ∧
    ∀ (a a' : α) (h : ACCorr P a a'), IsLat (flip P _ _ h.flipPair)

/-- Definition 3.11 (1): `Q` is obtained from `P` by a mutation: a flip of a lattice (by some
flip pair) whose result is a lattice. -/
def IsMutation (P Q : PartialOrder α) : Prop :=
  IsLat P ∧ IsLat Q ∧ ∃ (A B : Set α) (h : IsFlipPair P A B), Q = flip P A B h

/-- Definition 5.2: the lattice `P` is mutable: every lattice obtained from `P` by a finite
sequence of mutations is locally mutable. -/
def Mutable (P : PartialOrder α) : Prop :=
  IsLat P ∧ ∀ Q, ReflTransGen IsMutation P Q → LocallyMutable Q

open Classical in
/-- Conjecture 5.10 of K. Nagano, "Flip of lattices", arXiv:2605.09601: if `P` is a (finite)
mutable lattice, then the underlying undirected graph of its Hasse quiver is `N`-regular for some
constant `N`, i.e. all its vertices have the same degree `N`. (`SimpleGraph.hasse` is Mathlib's
undirected Hasse graph: `x` and `y` are adjacent iff one of them covers the other.) -/
def Statement : Prop :=
  ∀ (α : Type) [Fintype α] (P : PartialOrder α), Mutable P →
    ∃ N : ℕ, (@SimpleGraph.hasse α P.toPreorder).IsRegularOfDegree N

/-! ### Flips and covers -/

/-- In a finite poset `≤` is generated by the covers. -/
lemma le_chain [Finite α] (P : PartialOrder α) {x y : α} (h : P.le x y) :
    ReflTransGen (Cov P) x y := by
  classical
  let := Fintype.ofFinite α
  let := P
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  exact le_iff_reflTransGen_covBy.1 h

lemma cov_le {P : PartialOrder α} {x y : α} (h : Cov P x y) : P.le x y :=
  @CovBy.le α P.toPreorder _ _ h

lemma cov_ne {P : PartialOrder α} {x y : α} (h : Cov P x y) : x ≠ y :=
  @CovBy.ne α P.toPreorder _ _ h

lemma cov_eq {P : PartialOrder α} {x y w : α} (h : Cov P x y) (h1 : P.le x w) (h2 : P.le w y) :
    w = x ∨ w = y := by
  let := P
  exact CovBy.eq_or_eq h h1 h2

lemma cov_mk {P : PartialOrder α} {x y : α} (h : P.le x y) (hne : x ≠ y)
    (H : ∀ w, P.le x w → P.le w y → w = x ∨ w = y) : Cov P x y := by
  let := P
  refine ⟨lt_of_le_of_ne h hne, fun w h1 h2 => ?_⟩
  rcases H w h1.le h2.le with h3 | h3
  · exact h1.ne' h3
  · exact h2.ne h3

lemma mem_or {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) (x : α) :
    x ∈ A ∨ x ∈ B := by
  have hx : x ∈ A ∪ B := by rw [h.1]; trivial
  exact hx

lemma mem_down {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : P.le x y) (hy : y ∈ A) : x ∈ A :=
  (mem_or h x).resolve_right fun hx => h.2.2 y hy x hx hxy

lemma mem_up {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : P.le x y) (hx : x ∈ B) : y ∈ B :=
  (mem_or h y).resolve_left fun hy => h.2.2 y hy x hx hxy

lemma le_flip_A [Finite α] {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : P.le x y) (hy : y ∈ A) : (flip P A B h).le x y := by
  have hc := le_chain P hxy
  clear hxy
  induction hc with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    have hb := mem_down h (cov_le hs) hy
    exact ReflTransGen.tail (ih hb) (Or.inl ⟨hb, hy, hs⟩)

lemma le_flip_B [Finite α] {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : P.le x y) (hx : x ∈ B) : (flip P A B h).le x y := by
  have hc := le_chain P hxy
  clear hxy
  induction hc using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | head hs _ ih =>
    have hb := mem_up h (cov_le hs) hx
    exact ReflTransGen.head (Or.inr (Or.inl ⟨hx, hb, hs⟩)) (ih hb)

/-- A flipped relation from `B` to `A` passes through exactly one reversed cover. -/
lemma crossing {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : (flip P A B h).le x y) (hx : x ∈ B) (hy : y ∈ A) :
    ∃ u v, u ∈ B ∧ v ∈ A ∧ P.le x u ∧ Cov P v u ∧ P.le v y := by
  have hxy' : ReflTransGen (FlipCov P A B) x y := hxy
  clear hxy
  induction hxy' with
  | refl => exact (h.2.2 x hy x hx (P.le_refl x)).elim
  | @tail b c hb hs ih =>
    rcases hs with ⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _, h3⟩
    · obtain ⟨u, v, hu, hv, h4, h5, h6⟩ := ih h1
      exact ⟨u, v, hu, hv, h4, h5, P.le_trans _ _ _ h6 (cov_le h3)⟩
    · exact (h.2.2 c hy c h2 (P.le_refl c)).elim
    · exact ⟨b, c, h1, hy, (flip_of_mem_B h hb h1).2, h3, P.le_refl c⟩

/-- Lemma 3.4 (4): `≺_{L'}` is the cover relation of the flip. -/
lemma cov_flip {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) (x y : α) :
    Cov (flip P A B h) x y ↔ FlipCov P A B x y := by
  constructor
  · intro hc
    have hle : ReflTransGen (FlipCov P A B) x y := cov_le hc
    rcases ReflTransGen.cases_head hle with he | ⟨w, hw, hwy⟩
    · exact (cov_ne hc he).elim
    · have hxw : (flip P A B h).le x w := ReflTransGen.single hw
      rcases cov_eq hc hxw hwy with he | he
      · subst he
        rcases hw with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> exact (cov_ne h3 rfl).elim
      · subst he; exact hw
  · intro hc
    refine cov_mk (ReflTransGen.single hc) ?_ ?_
    · rintro rfl
      rcases hc with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> exact cov_ne h3 rfl
    · intro w hxw hwy
      rcases hc with ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have h4 := flip_of_mem_A h hxw h1
        exact cov_eq h3 h4.2 (flip_of_mem_A h hwy h4.1).2
      · have h4 := flip_of_mem_B h hwy h2
        exact cov_eq h3 (flip_of_mem_B h hxw h4.1).2 h4.2
      · rcases mem_or h w with hw | hw
        · right
          obtain ⟨u, v, _, _, h5, h6, h7⟩ := crossing h hxw h1 hw
          have hwy' := (flip_of_mem_A h hwy hw).2
          have hyu := P.le_trans _ _ _ (cov_le h3) h5
          rcases cov_eq h6 (P.le_trans _ _ _ h7 hwy') hyu with he | he
          · subst he; exact P.le_antisymm _ _ hwy' h7
          · subst he; exact (cov_ne h3 (P.le_antisymm _ _ (cov_le h3) h5)).elim
        · left
          obtain ⟨u, v, _, _, h5, h6, h7⟩ := crossing h hwy hw h2
          have hxw' := (flip_of_mem_B h hxw hw).2
          have hvx := P.le_trans _ _ _ h7 (cov_le h3)
          rcases cov_eq h6 hvx (P.le_trans _ _ _ hxw' h5) with he | he
          · subst he; exact (cov_ne h3 (P.le_antisymm _ _ (cov_le h3) h7)).elim
          · subst he; exact P.le_antisymm _ _ h5 hxw'

/-- The undirected Hasse graph. -/
abbrev HG (P : PartialOrder α) : SimpleGraph α := @SimpleGraph.hasse α P.toPreorder

lemma HG_adj (P : PartialOrder α) (x y : α) : (HG P).Adj x y ↔ Cov P x y ∨ Cov P y x := Iff.rfl

/-- Lemma 3.4 (5): a flip does not change the undirected Hasse graph. -/
lemma HG_flip {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) :
    HG (flip P A B h) = HG P := by
  ext x y
  rw [HG_adj, HG_adj, cov_flip, cov_flip]
  constructor
  · rintro (h1 | h1) <;> rcases h1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> tauto
  · have key : ∀ x y, Cov P x y → FlipCov P A B x y ∨ FlipCov P A B y x := by
      intro x y hc
      rcases mem_or h y with hy | hy
      · exact Or.inl (Or.inl ⟨mem_down h (cov_le hc) hy, hy, hc⟩)
      · rcases mem_or h x with hx | hx
        · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, hc⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, hc⟩))
    rintro (h1 | h1)
    · exact key _ _ h1
    · exact (key _ _ h1).symm

/-- After the flip at the atom `a`, the element `a` is the least one. -/
lemma flip_least [Finite α] {P : PartialOrder α} {a a' z : α} (h : ACCorr P a a')
    (hz : ∀ x, P.le z x) (hza : Cov P z a) (x : α) : (flip P _ _ h.flipPair).le a x := by
  rcases mem_or h.flipPair x with hx | hx
  · refine ReflTransGen.head (b := z) (Or.inr (Or.inr ⟨P.le_refl a, hz a', hza⟩)) ?_
    exact le_flip_A h.flipPair (hz x) hx
  · exact le_flip_B h.flipPair hx (P.le_refl a)

/-! ### The main argument -/

/-- Below the join of two atoms `a, b` there is no third atom. -/
lemma two_atoms {P : PartialOrder α} (hP : LocallyMutable P) {z a b e y : α}
    (hz : ∀ x, P.le z x) (ha : Cov P z a) (hb : Cov P z b) (he : Cov P z e)
    (hy : @IsLUB α P.toLE {a, b} y) (hey : P.le e y) (hea : e ≠ a) : e = b := by
  by_contra heb
  obtain ⟨e', h⟩ := hP.2.1 e ⟨z, hz, he⟩
  have key : ∀ d, Cov P z d → e ≠ d → P.le d e' := by
    intro d hd hne
    rcases mem_or h.flipPair d with hd' | hd'
    · exact hd'
    · rcases cov_eq hd (cov_le he) hd' with h1 | h1
      · exact (cov_ne he h1.symm).elim
      · exact (hne h1).elim
  have hy' : P.le y e' := by
    refine hy.2 ?_
    rintro d (rfl | rfl)
    · exact key _ ha hea
    · exact key _ hb heb
  exact h.flipPair.2.2 e' (P.le_refl e') e (P.le_refl e) (P.le_trans _ _ _ hey hy')

/-- If `y` is the join of the atom `a` and an element `b` below `a'`, then `y` covers some
`q ≤ a'` with `b ≤ q`. -/
lemma exists_wall [Finite α] {P : PartialOrder α} {a a' b y : α} (h : ACCorr P a a')
    (hb : P.le b a') (hy : @IsLUB α P.toLE {a, b} y) :
    ∃ q, P.le q a' ∧ Cov P q y ∧ P.le b q := by
  have hay : P.le a y := hy.1 (Or.inl rfl)
  have hby : P.le b y := hy.1 (Or.inr rfl)
  rcases ReflTransGen.cases_tail (le_chain P hby) with he | ⟨q, hq, hqy⟩
  · subst he; exact (h.flipPair.2.2 _ hb a (P.le_refl a) hay).elim
  · have hbq : P.le b q := by
      clear hqy
      induction hq with
      | refl => exact P.le_refl b
      | tail _ hs ih => exact P.le_trans _ _ _ ih (cov_le hs)
    refine ⟨q, ?_, hqy, hbq⟩
    rcases mem_or h.flipPair q with h1 | h1
    · exact h1
    · have : P.le y q := by
        refine hy.2 ?_
        rintro d (rfl | rfl)
        · exact h1
        · exact hbq
      exact (cov_ne hqy (P.le_antisymm _ _ (cov_le hqy) this)).elim

/-- The key step: a cover `c` of the atom `a` lies below `a ∨ b` for at most one atom `b ≠ a`. -/
lemma key_inj [Finite α] {P : PartialOrder α} (hP : LocallyMutable P) {z a b b' c y y' : α}
    (hz : ∀ x, P.le z x) (ha : Cov P z a) (hb : Cov P z b) (hb' : Cov P z b')
    (hba : b ≠ a) (hba' : b' ≠ a) (hc : Cov P a c)
    (hy : @IsLUB α P.toLE {a, b} y) (hy' : @IsLUB α P.toLE {a, b'} y')
    (hcy : P.le c y) (hcy' : P.le c y') : b = b' := by
  obtain ⟨a', h⟩ := hP.2.1 a ⟨z, hz, ha⟩
  have hF := h.flipPair
  have memA : ∀ d, Cov P z d → d ≠ a → P.le d a' := by
    intro d hd hne
    rcases mem_or hF d with hd' | hd'
    · exact hd'
    · rcases cov_eq hd (cov_le ha) hd' with h1 | h1
      · exact (cov_ne ha h1.symm).elim
      · exact (hne h1.symm).elim
  obtain ⟨⟨j, hj⟩, _⟩ := hP.2.2.2 a a' h z c
  have hzj : (flip P _ _ hF).le z j := hj.1 (Or.inl rfl)
  have hcj : (flip P _ _ hF).le c j := hj.1 (Or.inr rfl)
  have hjA := flip_of_mem_A hF hzj (hz a')
  have low : ∀ b y, Cov P z b → b ≠ a → @IsLUB α P.toLE {a, b} y → P.le c y → P.le j y := by
    intro b y hb hba hy hcy
    obtain ⟨q, hq, hqy, _⟩ := exists_wall h (memA b hb hba) hy
    have hjq : (flip P _ _ hF).le j q := by
      refine hj.2 ?_
      rintro d (rfl | rfl)
      · exact le_flip_A hF (hz q) hq
      · refine ReflTransGen.tail (b := y) (le_flip_B hF hcy (cov_le hc)) ?_
        exact Or.inr (Or.inr ⟨hy.1 (Or.inl rfl), hq, hqy⟩)
    exact P.le_trans _ _ _ (flip_of_mem_A hF hjq hjA.1).2 (cov_le hqy)
  have hjz : z ≠ j := by
    rintro rfl
    obtain ⟨u, v, hu, _, h5, h6, h7⟩ := crossing hF hcj (cov_le hc) (hz a')
    have hvz : v = z := P.le_antisymm _ _ h7 (hz v)
    subst hvz
    rcases cov_eq h6 (cov_le ha) hu with h1 | h1
    · exact cov_ne ha h1.symm
    · subst h1; exact cov_ne hc (P.le_antisymm _ _ (cov_le hc) h5)
  rcases ReflTransGen.cases_head (le_chain P (hz j)) with he | ⟨e, he, hej⟩
  · exact (hjz he).elim
  have hej' : P.le e j := by
    clear he
    induction hej using ReflTransGen.head_induction_on with
    | refl => exact P.le_refl j
    | head hs _ ih => exact P.le_trans _ _ _ (cov_le hs) ih
  have hea : e ≠ a := by
    rintro rfl
    exact hF.2.2 j hjA.1 e (P.le_refl e) hej'
  have h1 := two_atoms hP hz ha hb he hy (P.le_trans _ _ _ hej' (low b y hb hba hy hcy)) hea
  have h2 := two_atoms hP hz ha hb' he hy' (P.le_trans _ _ _ hej' (low b' y' hb' hba' hy' hcy')) hea
  exact h1.symm.trans h2

/-- For an atom `a` there are at least as many neighbours of `a` as of the least element. -/
lemma degree_le [Finite α] {P : PartialOrder α} (hP : LocallyMutable P) {z a : α}
    (hz : ∀ x, P.le z x) (ha : Cov P z a) :
    ((HG P).neighborSet z).ncard ≤ ((HG P).neighborSet a).ncard := by
  have hnb : ∀ b, b ∈ (HG P).neighborSet z → Cov P z b := by
    intro b hb
    rcases (HG_adj P z b).1 hb with h1 | h1
    · exact h1
    · exact (cov_ne h1 (P.le_antisymm _ _ (cov_le h1) (hz b))).elim
  have ex : ∀ b, ∃ c, b ∈ (HG P).neighborSet z →
      (b = a ∧ c = z) ∨ (b ≠ a ∧ Cov P a c ∧ ∃ y, @IsLUB α P.toLE {a, b} y ∧ P.le c y) := by
    intro b
    by_cases hb : b ∈ (HG P).neighborSet z
    · by_cases hba : b = a
      · exact ⟨z, fun _ => Or.inl ⟨hba, rfl⟩⟩
      · obtain ⟨⟨y, hy⟩, _⟩ := hP.1 a b
        rcases ReflTransGen.cases_head (le_chain P (hy.1 (Or.inl rfl) : P.le a y)) with
          he | ⟨c, hc, hcy⟩
        · subst he
          have hba' : P.le b a := hy.1 (Or.inr rfl)
          rcases cov_eq ha (hz b) hba' with h1 | h1
          · exact (cov_ne (hnb b hb) h1.symm).elim
          · exact (hba h1).elim
        · refine ⟨c, fun _ => Or.inr ⟨hba, hc, y, hy, ?_⟩⟩
          clear hc
          induction hcy using ReflTransGen.head_induction_on with
          | refl => exact P.le_refl y
          | head hs _ ih => exact P.le_trans _ _ _ (cov_le hs) ih
    · exact ⟨z, fun h => (hb h).elim⟩
  choose f hf using ex
  have hzc : ∀ c, Cov P a c → c ≠ z := by
    rintro c hc rfl
    exact cov_ne ha (P.le_antisymm _ _ (cov_le ha) (cov_le hc))
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
  · intro b hb
    rcases hf b hb with ⟨_, h2⟩ | ⟨_, h2, _⟩
    · rw [h2]; exact (HG_adj P a z).2 (Or.inr ha)
    · exact (HG_adj P a _).2 (Or.inl h2)
  · intro b hb b' hb' hbb
    rcases hf b hb with ⟨h1, h2⟩ | ⟨h1, h2, y, hy, hcy⟩ <;>
      rcases hf b' hb' with ⟨h1', h2'⟩ | ⟨h1', h2', y', hy', hcy'⟩
    · rw [h1, h1']
    · exact (hzc _ h2' (hbb.symm.trans h2)).elim
    · exact (hzc _ h2 (hbb.trans h2')).elim
    · exact key_inj hP hz ha (hnb b hb) (hnb b' hb') h1 h1' h2 hy hy' hcy (hbb ▸ hcy')

/-- Every element `x` is the least element of a lattice reached by mutations, on the same graph,
and has the same degree as the original least element. -/
lemma reach [Finite α] {P : PartialOrder α} (hP : Mutable P) {z : α} (hz : ∀ x, P.le z x) (x : α) :
    ∃ Q, ReflTransGen IsMutation P Q ∧ HG Q = HG P ∧ (∀ w, Q.le x w) ∧
      ((HG P).neighborSet x).ncard = ((HG P).neighborSet z).ncard := by
  have hc := le_chain P (hz x)
  induction hc with
  | refl => exact ⟨P, ReflTransGen.refl, rfl, hz, rfl⟩
  | @tail u w _ hs ih =>
    obtain ⟨Q, hQ, hG, hu, hd⟩ := ih
    have hLQ := hP.2 Q hQ
    have huw : Cov Q u w := by
      have : (HG Q).Adj u w := by rw [hG]; exact (HG_adj P u w).2 (Or.inl hs)
      rcases (HG_adj Q u w).1 this with h1 | h1
      · exact h1
      · exact (cov_ne h1 (Q.le_antisymm _ _ (cov_le h1) (hu w))).elim
    obtain ⟨w', h⟩ := hLQ.2.1 w ⟨u, hu, huw⟩
    have hmut : IsMutation Q (flip Q _ _ h.flipPair) :=
      ⟨hLQ.1, hLQ.2.2.2 w w' h, _, _, h.flipPair, rfl⟩
    have hR := hQ.tail hmut
    have hGR : HG (flip Q _ _ h.flipPair) = HG P := (HG_flip h.flipPair).trans hG
    have hw := flip_least h hu huw
    refine ⟨_, hR, hGR, hw, ?_⟩
    have hwu : Cov (flip Q _ _ h.flipPair) w u :=
      (cov_flip h.flipPair w u).2 (Or.inr (Or.inr ⟨Q.le_refl w, hu w', huw⟩))
    have h1 := degree_le hLQ hu huw
    have h2 := degree_le (hP.2 _ hR) hw hwu
    rw [hG] at h1
    rw [hGR] at h2
    omega

/-- A nonempty finite lattice has a least element. -/
lemma exists_least [Finite α] [Nonempty α] {P : PartialOrder α} (hP : IsLat P) :
    ∃ z, ∀ x, P.le z x := by
  let := P
  obtain ⟨m, hm⟩ := (Set.finite_univ (α := α)).exists_minimal Set.univ_nonempty
  refine ⟨m, fun x => ?_⟩
  obtain ⟨_, i, hi⟩ := hP m x
  have h1 : i ≤ m := hi.1 (Or.inl rfl)
  have h2 : i ≤ x := hi.1 (Or.inr rfl)
  exact (hm.2 trivial h1).trans h2

lemma ncard_deg (G : SimpleGraph α) (x : α) [Fintype (G.neighborSet x)] :
    (G.neighborSet x).ncard = G.degree x := by
  rw [Set.ncard_eq_toFinset_card']; rfl

/-- Conjecture 5.10 of arXiv:2605.09601 is true. -/
theorem solution : Statement := by
  classical
  intro α _ P hP
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨0, fun x => (hα.false x).elim⟩
  obtain ⟨z, hz⟩ := exists_least hP.1
  refine ⟨((HG P).neighborSet z).ncard, fun x => ?_⟩
  obtain ⟨_, _, _, _, h⟩ := reach hP hz x
  exact (@ncard_deg α (HG P) x (_)).symm.trans h

end Swarm
