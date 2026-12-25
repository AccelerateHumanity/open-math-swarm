import Mathlib

/-!
Conjecture 7.15 of K. Nagano, "Flip of lattices", arXiv:2605.09601v2 (also Conjectures 1.8, 5.11).
DRAFT, NOT A PROOF OF THE CONJECTURE. The file contains the full statement (`Statement`, not proved)
and a sorry-free proof (`parts_one_two_of_atomData`) that parts (1) and (2) follow from a property
of the atoms and coatoms of the Ordovician orders (`AtomData`), which is left as a hypothesis.
The proof of that property, and of part (3), in writeup.md uses sign-coherence of c-vectors and the
completeness of finite type g-vector fans, which Mathlib does not have, and a finite check for H3, H4.
-/

namespace Swarm

open Relation

section Posets

variable {V : Type*}

/-- `y` covers `x` in the partial order `L`. -/
def Cov (L : PartialOrder V) (x y : V) : Prop :=
  L.le x y ∧ x ≠ y ∧ ∀ z, L.le x z → L.le z y → z = x ∨ z = y

/-- `z` is the least element of `L`. -/
def IsLeastElt (L : PartialOrder V) (z : V) : Prop := ∀ x, L.le z x

/-- `z` is the greatest element of `L`. -/
def IsGreatestElt (L : PartialOrder V) (z : V) : Prop := ∀ x, L.le x z

/-- `j` is the join of `x` and `y` in `L`. -/
def IsJoin (L : PartialOrder V) (x y j : V) : Prop :=
  L.le x j ∧ L.le y j ∧ ∀ u, L.le x u → L.le y u → L.le j u

/-- `m` is the meet of `x` and `y` in `L`. -/
def IsMeet (L : PartialOrder V) (x y m : V) : Prop :=
  L.le m x ∧ L.le m y ∧ ∀ u, L.le u x → L.le u y → L.le u m

/-- The partial order `L` is a lattice. -/
def IsLatticeOrder (L : PartialOrder V) : Prop :=
  ∀ x y, (∃ j, IsJoin L x y j) ∧ ∃ m, IsMeet L x y m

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

/-- `p` is a covering chain of length `m` from `x` to `y` (Definition 2.1). -/
def IsCoveringChain (L : PartialOrder V) (m : ℕ) (p : ℕ → V) (x y : V) : Prop :=
  p 0 = x ∧ p m = y ∧ ∀ i < m, Cov L (p i) (p (i + 1))

/-- The interval `[x, y]` is an `(m, n)`-polygon, `p` and `q` being its two covering chains, of
lengths `m, n ≥ 2`: they exhaust the interval, and elements of different chains are comparable
only if one of them is `x` or `y` (so that the Hasse diagram of the interval is a cycle). -/
def IsPolygonWith (L : PartialOrder V) (m n : ℕ) (p q : ℕ → V) (x y : V) : Prop :=
  2 ≤ m ∧ 2 ≤ n ∧ IsCoveringChain L m p x y ∧ IsCoveringChain L n q x y ∧
  (∀ z, L.le x z → L.le z y → (∃ i ≤ m, z = p i) ∨ ∃ i ≤ n, z = q i) ∧
  ∀ i j, 0 < i → i < m → 0 < j → j < n → ¬ L.le (p i) (q j) ∧ ¬ L.le (q j) (p i)

/-- The interval `[x, y]` is an `(m, n)`-polygon. -/
def IsPolygon (L : PartialOrder V) (m n : ℕ) (x y : V) : Prop :=
  ∃ p q, IsPolygonWith L m n p q x y

/-- Polygonal lattices, as in Conjecture 7.15 (2). -/
def Polygonal (L : PartialOrder V) : Prop :=
  (∀ x y z j, Cov L x y → Cov L x z → y ≠ z → IsJoin L y z j → ∃ m n, IsPolygon L m n x j) ∧
  (∀ x y z w, Cov L x z → Cov L y z → x ≠ y → IsMeet L x y w → ∃ m n, IsPolygon L m n w z)

/-- Construction 7.7: there is an arrow labelled `k ≥ 3` from the atom `a` to the atom `b` if
`[0, a ∨ b]` is a polygon whose chain through `a` has length `k` and whose chain through `b`
has length `2`. -/
def AtomArrow (L : PartialOrder V) (a b : V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ z j p q, IsLeastElt L z ∧ IsJoin L a b j ∧ IsPolygonWith L k 2 p q z j ∧
    p 1 = a ∧ q 1 = b

end Posets

section Cambrian

variable {n : ℕ} [NeZero n] {M : CoxeterMatrix (Fin n)} {W : Type*} [Group W]

/-- The word (as an element of `W`) read off at the positions `P` of
`c^∞ = s_{e 0} s_{e 1} ⋯ s_{e (n-1)} | s_{e 0} s_{e 1} ⋯`. -/
noncomputable def wordProd (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)) (P : Finset ℕ) : W :=
  ((P.sort (· ≤ ·)).map fun p => cs.simple (e (Fin.ofNat n p))).prod

/-- `P` is the set of positions in `c^∞` of a reduced word for `w`. -/
def IsReducedAt (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)) (w : W) (P : Finset ℕ) : Prop :=
  wordProd cs e P = w ∧ P.card = cs.length w

/-- `P` is the set of positions of the `c`-sorting word of `w`: the lexicographically leftmost
subword of `c^∞` that is a reduced word of `w` (Definition 7.1). -/
def IsSortingWord (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)) (w : W) (P : Finset ℕ) : Prop :=
  IsReducedAt cs e w P ∧ ∀ Q, IsReducedAt cs e w Q → Q ≠ P →
    ∃ p ∈ P, p ∉ Q ∧ ∀ r < p, (r ∈ P ↔ r ∈ Q)

/-- `w` is `c`-sortable: the blocks of its `c`-sorting word decrease weakly (Definition 7.1). -/
def IsSortable (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)) (w : W) : Prop :=
  ∃ P, IsSortingWord cs e w P ∧ ∀ p, p + n ∈ P → p ∈ P

/-- `L` is the Cambrian lattice `Camb(c)`, `c = s_{e 0} ⋯ s_{e (n-1)}`, realised on the
`c`-sortable elements (the least elements of the classes of the Cambrian congruence)
with the right weak order. Coxeter quivers and Coxeter elements correspond (Definition 7.2),
so `e` ranges over all orientations of the Coxeter diagram. -/
def IsCambrian (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n))
    (L : PartialOrder {w : W // IsSortable cs e w}) : Prop :=
  ∀ x y, L.le x y ↔ cs.length x.1 + cs.length (x.1⁻¹ * y.1) = cs.length y.1

/-- `L` is an Ordovician order (Definitions 4.15 and 7.10): it is obtained from the Cambrian
lattice by finitely many flips and has a least element. -/
def IsOrdovician (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n))
    (L : PartialOrder {w : W // IsSortable cs e w}) : Prop :=
  ∃ L₀, IsCambrian cs e L₀ ∧ ReflTransGen IsFlip L₀ L ∧ ∃ z, IsLeastElt L z

end Cambrian

/-- A weighted quiver (Section 7) on the vertex set `I`, without loops and 2-cycles:
`num i j` is the number of arrows `i → j`, `wt i` the weight of `i`. -/
structure WQuiver (I : Type*) where
  /-- number of arrows -/
  num : I → I → ℕ
  /-- weights -/
  wt : I → ℕ
  wt_pos : ∀ i, 0 < wt i
  no_two_cycle : ∀ i j, num i j = 0 ∨ num j i = 0

namespace WQuiver

variable {I : Type*} [DecidableEq I]

/-- Number of arrows `i → j` after steps (1) and (2) of Definition 7.12. -/
def preMut (Q : WQuiver I) (k i j : I) : ℕ :=
  if i = k ∨ j = k then Q.num j i
  else Q.num i j + Q.num i k * Q.num k j * ((Q.wt i).gcd (Q.wt j) * Q.wt k) /
    ((Q.wt i).gcd (Q.wt k) * (Q.wt k).gcd (Q.wt j))

/-- Mutation of weighted quivers (Definition 7.12), step (3) cancels 2-cycles. -/
def mutate (Q : WQuiver I) (k : I) : WQuiver I where
  num i j := Q.preMut k i j - Q.preMut k j i
  wt := Q.wt
  wt_pos := Q.wt_pos
  no_two_cycle i j := by omega

/-- Condition (⋆) of Construction 7.13. -/
def Star (Q : WQuiver I) : Prop :=
  ∀ i j, EqvGen (fun a b => Q.num a b ≠ 0) i j →
    Q.wt i = Q.wt j ∨ Q.wt i = 2 * Q.wt j ∨ Q.wt j = 2 * Q.wt i ∨
      Q.wt i = 3 * Q.wt j ∨ Q.wt j = 3 * Q.wt i

/-- The label `3`, `4` or `6` of an arrow of `B(Q)` (Construction 7.13). -/
def HasLabel (Q : WQuiver I) (i j : I) (k : ℕ) : Prop :=
  (k = 3 ∧ Q.wt i = Q.wt j) ∨ (k = 4 ∧ (Q.wt i = 2 * Q.wt j ∨ Q.wt j = 2 * Q.wt i)) ∨
    (k = 6 ∧ (Q.wt i = 3 * Q.wt j ∨ Q.wt j = 3 * Q.wt i))

end WQuiver

/-- The labelled quiver read off the atoms of `L` (Construction 7.7) is isomorphic, through the
bijection `φ` from vertices to atoms, to the labelled quiver `B(Q)`. -/
def Corresponds {V I : Type*} (L : PartialOrder V) (φ : I → V) (Q : WQuiver I) : Prop :=
  Function.Injective φ ∧ (∀ a, IsAtomOf L a ↔ ∃ i, φ i = a) ∧ (∀ i j, Q.num i j ≤ 1) ∧
  ∀ i j k, AtomArrow L (φ i) (φ j) k ↔ Q.num i j = 1 ∧ Q.HasLabel i j k

/-- Conjecture 7.15 of arXiv:2605.09601 (with Conjectures 1.8 and 5.11), for every finite Coxeter
system of rank `n ≥ 1` and every orientation of its diagram.
(1) Every finite-type Ordovician order is a lattice, and every finite-type Cambrian lattice is
mutable. (2) In an Ordovician lattice, `[0, a ∨ b]` is a `(2, m)`-polygon for distinct atoms `a, b`,
and the lattice is polygonal. (3) If the type is Dynkin (all labels in `{2, 3, 4, 6}`) and the
Ordovician lattice `L` corresponds to `B(Q)` with `Q` satisfying (⋆), then the flip of `L` at the
atom `i` corresponds to `B(μ_i(Q))`. -/
def Statement : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : CoxeterMatrix (Fin n)) (W : Type) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)),
    ((∀ L, IsOrdovician cs e L → IsLatticeOrder L) ∧ ∀ L, IsCambrian cs e L → Mutable L) ∧
    (∀ L, IsOrdovician cs e L → IsLatticeOrder L →
      (∀ a b z j, IsAtomOf L a → IsAtomOf L b → a ≠ b → IsLeastElt L z → IsJoin L a b j →
        ∃ m, IsPolygon L 2 m z j) ∧ Polygonal L) ∧
    ((∀ i j, i ≠ j → M i j ∈ ({2, 3, 4, 6} : Set ℕ)) →
      ∀ L, IsOrdovician cs e L → IsLatticeOrder L →
        ∀ (φ : Fin n → {w : W // IsSortable cs e w}) (Q : WQuiver (Fin n)),
          Q.Star → Corresponds L φ Q →
          ∀ i L', IsFlipBy L {x | ¬ L.le (φ i) x} L' →
            (Q.mutate i).Star ∧ ∃ φ', Corresponds L' φ' (Q.mutate i))

/-! ## Order-theoretic reduction of parts (1) and (2) to atoms and coatoms -/

section Reduction

variable {V : Type*}

theorem Cov.le {L : PartialOrder V} {x y : V} (h : Cov L x y) : L.le x y := h.1

/-- In a finite poset the order is generated by the covers. -/
theorem rtg_cov [Finite V] (L : PartialOrder V) {x y : V} (h : L.le x y) :
    ReflTransGen (Cov L) x y := by
  classical
  let _ := L
  have := Fintype.ofFinite V
  have wf : WellFounded (fun a b : V => a < b) := wellFounded_lt
  induction y using wf.induction with
  | _ y ih =>
    by_cases hxy : x = y
    · subst hxy; exact ReflTransGen.refl
    · have hlt : x < y := lt_of_le_of_ne h hxy
      obtain ⟨t, ⟨ht1, ht2⟩, htm⟩ := (Set.toFinite {t : V | x ≤ t ∧ t < y}).exists_maximal
        ⟨x, le_refl x, hlt⟩
      refine (ih t ht2 ht1).tail ⟨ht2.le, ht2.ne, ?_⟩
      intro z hz1 hz2
      by_cases hzy : z = y
      · exact Or.inr hzy
      · left
        exact le_antisymm (htm ⟨le_trans ht1 hz1, lt_of_le_of_ne hz2 hzy⟩ hz1) hz1

theorem rtg_le (L : PartialOrder V) {x y : V} (h : ReflTransGen (Cov L) x y) : L.le x y := by
  induction h with
  | refl => exact L.le_refl _
  | tail _ h3 ih => exact L.le_trans _ _ _ ih h3.1

/-- An element different from `x` above `x` lies above a cover of `x`. -/
theorem exists_cov [Finite V] (L : PartialOrder V) {x y : V} (h : L.le x y) (hne : x ≠ y) :
    ∃ a, Cov L x a ∧ L.le a y := by
  rcases ReflTransGen.cases_head (rtg_cov L h) with h1 | ⟨a, h1, h2⟩
  · exact absurd h1 hne
  · exact ⟨a, h1, rtg_le L h2⟩

theorem rtg_flip_imp {L : PartialOrder V} {A : Set V} {x y : V}
    (h : ReflTransGen (FlipCov L A) x y) : (x ∈ A → y ∈ A) ∧ ((x ∈ A ↔ y ∈ A) → L.le x y) := by
  induction h with
  | refl => exact ⟨id, fun _ => L.le_refl _⟩
  | tail _ h3 ih =>
    obtain ⟨i1, i2⟩ := ih
    rcases h3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨fun _ => h2, fun h => L.le_trans _ _ _ (i2 ⟨fun _ => h1, fun _ => h.2 h2⟩) h3.1⟩
    · exact ⟨fun h => absurd (i1 h) h1, fun h => L.le_trans _ _ _
        (i2 ⟨i1, fun h' => absurd h' h1⟩) h3.1⟩
    · exact ⟨fun _ => h2, fun h => absurd (i1 (h.2 h2)) h1⟩

theorem le_imp_rtg_flip [Finite V] {L : PartialOrder V} {A : Set V} (hA : IsFlipPair L A) {x y : V}
    (hs : x ∈ A ↔ y ∈ A) (h : L.le x y) : ReflTransGen (FlipCov L A) x y := by
  have key := rtg_cov L h
  by_cases hy : y ∈ A
  · clear hs h
    induction key using ReflTransGen.head_induction_on with
    | refl => exact ReflTransGen.refl
    | @head a b h1 h2 ih =>
      have hb : b ∈ A := by
        by_contra hb; exact hA _ hy _ hb (rtg_le L h2)
      have ha : a ∈ A := by
        by_contra ha; exact hA _ hb _ ha h1.1
      exact ih.head (Or.inl ⟨ha, hb, h1⟩)
  · have hx : x ∉ A := fun h => hy (hs.1 h)
    clear hs h
    induction key with
    | refl => exact ReflTransGen.refl
    | @tail b c h1 h2 ih =>
      have hb : b ∉ A := fun hb => hA _ hb _ hx (rtg_le L h1)
      exact (ih hb).tail (Or.inr (Or.inl ⟨hb, hy, h2⟩))

/-- Lemma 3.4 (1): the flip is a poset. -/
@[instance_reducible] def flipOrder (L : PartialOrder V) (A : Set V) : PartialOrder V where
  le := ReflTransGen (FlipCov L A)
  lt x y := ReflTransGen (FlipCov L A) x y ∧ ¬ ReflTransGen (FlipCov L A) y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm x y h1 h2 := by
    have a := rtg_flip_imp h1
    have b := rtg_flip_imp h2
    exact L.le_antisymm _ _ (a.2 ⟨a.1, b.1⟩) (b.2 ⟨b.1, a.1⟩)

theorem isFlipBy_flipOrder {L : PartialOrder V} {A : Set V} (hA : IsFlipPair L A) :
    IsFlipBy L A (flipOrder L A) := ⟨hA, fun _ _ => Iff.rfl⟩

theorem IsFlipBy.le_iff [Finite V] {L L' : PartialOrder V} {A : Set V} (h : IsFlipBy L A L')
    {x y : V} (hs : x ∈ A ↔ y ∈ A) : L'.le x y ↔ L.le x y := by
  rw [h.2]
  exact ⟨fun h1 => (rtg_flip_imp h1).2 hs, le_imp_rtg_flip h.1 hs⟩

theorem IsFlipBy.mem {L L' : PartialOrder V} {A : Set V} (h : IsFlipBy L A L')
    {x y : V} (hs : L'.le x y) : x ∈ A → y ∈ A := (rtg_flip_imp ((h.2 _ _).1 hs)).1

theorem flipPair_atom (L : PartialOrder V) (a : V) : IsFlipPair L {x | ¬ L.le a x} := by
  intro x hx y hy hyx
  exact hx (L.le_trans _ _ _ (not_not.1 hy) hyx)

/-- Lemma 4.13: the flip at the atom `a` has least element `a`. -/
theorem least_flip_atom [Finite V] {L L' : PartialOrder V} {a : V} (ha : IsAtomOf L a)
    (h : IsFlipBy L {x | ¬ L.le a x} L') : IsLeastElt L' a := by
  obtain ⟨o, ho, hoa⟩ := ha
  have hoA : ¬ L.le a o := fun h' => hoa.2.1 (L.le_antisymm _ _ hoa.1 h')
  intro x
  by_cases hx : L.le a x
  · exact (h.le_iff (by simp [hx, L.le_refl a])).2 hx
  · refine L'.le_trans _ o _ ?_ ((h.le_iff (by simp [hx, hoA])).2 (ho x))
    rw [h.2]
    exact ReflTransGen.single (Or.inr (Or.inr ⟨by simp [L.le_refl a], hoA, hoa⟩))

/-- Lemma 8 of the write-up, for a class `P` of posets with least elements that is closed under
flips at atoms: for every `z` there is a member of `P` with least element `z` in which every
interval `[z, u]`, `u ≥ z`, is unchanged, and is the whole set of elements below `u`. -/
theorem transfer [Finite V] (P : PartialOrder V → Prop)
    (h1 : ∀ L, P L → ∃ o, IsLeastElt L o)
    (h2 : ∀ L L' a, P L → IsAtomOf L a → IsFlipBy L {x | ¬ L.le a x} L' → P L')
    (z : V) : ∀ (N : ℕ) (L : PartialOrder V), P L → {w | L.le w z}.ncard ≤ N →
      ∃ M, P M ∧ IsLeastElt M z ∧ ∀ u, L.le z u → ∀ t, M.le t u ↔ L.le z t ∧ L.le t u := by
  intro N
  induction N with
  | zero =>
    intro L _ hN
    have : {w | L.le w z} = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hN)
    exact absurd (show z ∈ {w | L.le w z} from L.le_refl z) (by simp [this])
  | succ N ih =>
    intro L hL hN
    obtain ⟨o, ho⟩ := h1 L hL
    by_cases hoz : o = z
    · subst hoz
      exact ⟨L, hL, ho, fun u _ t => ⟨fun h => ⟨ho t, h⟩, fun h => h.2⟩⟩
    · obtain ⟨a, hoa, haz⟩ := exists_cov L (ho z) hoz
      have hat : IsAtomOf L a := ⟨o, ho, hoa⟩
      have hF := isFlipBy_flipOrder (flipPair_atom L a)
      set L' := flipOrder L {x | ¬ L.le a x}
      -- below an element of `{x | a ≤ x}` nothing new appears
      have hB : ∀ u, L.le a u → ∀ t, L'.le t u → L.le a t ∧ L.le t u := by
        intro u hu t ht
        have hta : L.le a t := by
          by_contra hta
          exact hF.mem ht hta hu
        exact ⟨hta, (hF.le_iff (by simp [hta, hu])).1 ht⟩
      have hlt : {w | L'.le w z} ⊂ {w | L.le w z} := by
        refine ⟨fun w hw => (hB z haz w hw).2, fun hsub => ?_⟩
        have := (hB z haz o (hsub (ho z))).1
        exact hoa.2.1 (L.le_antisymm _ _ hoa.1 this)
      have hcard := Set.ncard_lt_ncard hlt (Set.toFinite _)
      obtain ⟨M, hM, hz, hMu⟩ := ih L' (h2 L L' a hL hat hF) (by omega)
      refine ⟨M, hM, hz, fun u hu t => ?_⟩
      have hau := L.le_trans _ _ _ haz hu
      rw [hMu u ((hF.le_iff (by simp [haz, hau])).2 hu) t]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨h5, h6⟩ := hB u hau t h4
        exact ⟨(hF.le_iff (by simp [haz, h5])).1 h3, h6⟩
      · rintro ⟨h3, h4⟩
        have h5 := L.le_trans _ _ _ haz h3
        exact ⟨(hF.le_iff (by simp [haz, h5])).2 h3, (hF.le_iff (by simp [h5, hau])).2 h4⟩

/-- A polygon depends only on the order on the interval. -/
theorem polygon_congr {L M : PartialOrder V} {m n : ℕ} {z w : V} (hzw : L.le z w)
    (h : ∀ u, L.le z u → L.le u w → ∀ t, M.le t u ↔ L.le z t ∧ L.le t u)
    (hp : IsPolygon M m n z w) : IsPolygon L m n z w := by
  have hw : ∀ t, M.le t w ↔ L.le z t ∧ L.le t w := h w hzw (L.le_refl w)
  obtain ⟨p, q, hm, hn, hP, hQ, hall, hinc⟩ := hp
  have chain : ∀ (k : ℕ) (r : ℕ → V), IsCoveringChain M k r z w →
      (∀ i ≤ k, L.le z (r i) ∧ L.le (r i) w) ∧ IsCoveringChain L k r z w := by
    intro k r hr
    obtain ⟨r0, rk, hc⟩ := hr
    have up : ∀ d ≤ k, M.le (r (k - d)) w := by
      intro d
      induction d with
      | zero => intro _; simp [rk]
      | succ d ih =>
        intro hd
        have hc' := (hc (k - (d + 1)) (by omega)).1
        rw [show k - (d + 1) + 1 = k - d by omega] at hc'
        exact M.le_trans _ _ _ hc' (ih (by omega))
    have mem : ∀ i ≤ k, L.le z (r i) ∧ L.le (r i) w := by
      intro i hi
      have := up (k - i) (by omega)
      rw [show k - (k - i) = i by omega] at this
      exact (hw _).1 this
    refine ⟨mem, r0, rk, fun i hi => ?_⟩
    obtain ⟨c1, c2, c3⟩ := hc i hi
    have mi := mem i (by omega)
    have mj := mem (i + 1) (by omega)
    refine ⟨((h _ mj.1 mj.2 _).1 c1).2, c2, fun t ht1 ht2 => ?_⟩
    have hzt := L.le_trans _ _ _ mi.1 ht1
    exact c3 t ((h t hzt (L.le_trans _ _ _ ht2 mj.2) _).2 ⟨mi.1, ht1⟩)
      ((h _ mj.1 mj.2 _).2 ⟨hzt, ht2⟩)
  obtain ⟨mP, cP⟩ := chain m p hP
  obtain ⟨mQ, cQ⟩ := chain n q hQ
  refine ⟨p, q, hm, hn, cP, cQ, ?_, ?_⟩
  · intro t h1 h2
    exact hall t ((h t h1 h2 _).2 ⟨L.le_refl z, h1⟩) ((hw t).2 ⟨h1, h2⟩)
  · intro i j hi hi' hj hj'
    obtain ⟨c1, c2⟩ := hinc i j hi hi' hj hj'
    have a := mP i (by omega)
    have b := mQ j (by omega)
    exact ⟨fun h' => c1 ((h _ b.1 b.2 _).2 ⟨a.1, h'⟩), fun h' => c2 ((h _ a.1 a.2 _).2 ⟨b.1, h'⟩)⟩

/-- `L` has the join property at the bottom: `a ∨ b` exists for distinct atoms and `[0, a ∨ b]`
is a `(2, m)`-polygon. -/
def AtomJoins (L : PartialOrder V) : Prop :=
  ∀ a b z, IsAtomOf L a → IsAtomOf L b → a ≠ b → IsLeastElt L z →
    ∃ j m, IsJoin L a b j ∧ IsPolygon L 2 m z j

/-- Lemma 9 of the write-up: two covers of any element have a join, spanning a polygon. -/
theorem join_of_covers [Finite V] (P : PartialOrder V → Prop)
    (h1 : ∀ L, P L → ∃ o, IsLeastElt L o)
    (h2 : ∀ L L' a, P L → IsAtomOf L a → IsFlipBy L {x | ¬ L.le a x} L' → P L')
    (h3 : ∀ L, P L → AtomJoins L) (h4 : ∀ L, P L → ∃ i, IsGreatestElt L i)
    {L : PartialOrder V} (hL : P L) {x y z : V} (hx : Cov L z x) (hy : Cov L z y) (hne : x ≠ y) :
    ∃ j m, IsJoin L x y j ∧ IsPolygon L 2 m z j := by
  obtain ⟨M, hM, hz, hMu⟩ := transfer P h1 h2 z _ L hL le_rfl
  have atom : ∀ u, Cov L z u → IsAtomOf M u := by
    intro u hu
    refine ⟨z, hz, hz u, hu.2.1, fun t _ ht => ?_⟩
    obtain ⟨a, b⟩ := (hMu u hu.1 t).1 ht
    exact hu.2.2 t a b
  obtain ⟨j, m, ⟨j1, j2, j3⟩, hp⟩ := h3 M hM x y z (atom x hx) (atom y hy) hne hz
  have least : ∀ u, L.le x u → L.le y u → L.le z j ∧ L.le j u := by
    intro u hu1 hu2
    have hu := L.le_trans _ _ _ hx.1 hu1
    exact (hMu u hu j).1 (j3 u ((hMu u hu x).2 ⟨hx.1, hu1⟩) ((hMu u hu y).2 ⟨hy.1, hu2⟩))
  obtain ⟨i, hi⟩ := h4 L hL
  have hzj := (least i (hi x) (hi y)).1
  refine ⟨j, m, ⟨((hMu j hzj x).1 j1).2, ((hMu j hzj y).1 j2).2,
    fun u a b => (least u a b).2⟩, polygon_congr hzj (fun u hu _ => hMu u hu) hp⟩

/-- The lemma of Björner, Edelman and Ziegler: if any two covers of an element have a join, then
any two elements with a common lower bound have a join. -/
theorem bez [Finite V] (L : PartialOrder V)
    (h : ∀ x y z, Cov L z x → Cov L z y → x ≠ y → ∃ j, IsJoin L x y j) (z : V) :
    ∀ x y, L.le z x → L.le z y → ∃ j, IsJoin L x y j := by
  let _ := L
  have wf : WellFounded (fun a b : V => b < a) := wellFounded_gt
  induction z using wf.induction with
  | _ z ih =>
    intro x y hx hy
    by_cases hzx : z = x
    · subst hzx; exact ⟨y, hy, L.le_refl y, fun u _ h => h⟩
    by_cases hzy : z = y
    · subst hzy; exact ⟨x, L.le_refl x, hx, fun u h _ => h⟩
    obtain ⟨x1, hx1, hx1x⟩ := exists_cov L hx hzx
    obtain ⟨y1, hy1, hy1y⟩ := exists_cov L hy hzy
    have lx : z < x1 := lt_of_le_of_ne hx1.1 hx1.2.1
    have ly : z < y1 := lt_of_le_of_ne hy1.1 hy1.2.1
    by_cases e : x1 = y1
    · subst e; exact ih x1 lx x y hx1x hy1y
    obtain ⟨w, w1, w2, w3⟩ := h x1 y1 z hx1 hy1 e
    obtain ⟨p, p1, p2, p3⟩ := ih x1 lx x w hx1x w1
    obtain ⟨q, q1, q2, q3⟩ := ih y1 ly p y (L.le_trans _ _ _ w2 p2) hy1y
    refine ⟨q, L.le_trans _ _ _ p1 q1, q2, fun u hu1 hu2 => q3 u (p3 u hu1 (w3 u ?_ ?_)) hu2⟩
    · exact L.le_trans _ _ _ hx1x hu1
    · exact L.le_trans _ _ _ hy1y hu2

/-- The opposite order. -/
@[instance_reducible] def dual (L : PartialOrder V) : PartialOrder V where
  le x y := L.le y x
  lt x y := L.le y x ∧ ¬ L.le x y
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := L.le_refl
  le_trans _ _ _ h1 h2 := L.le_trans _ _ _ h2 h1
  le_antisymm _ _ h1 h2 := L.le_antisymm _ _ h2 h1

theorem dual_dual (L : PartialOrder V) : dual (dual L) = L := by
  apply PartialOrder.ext
  intro x y
  exact Iff.rfl

theorem cov_dual {L : PartialOrder V} {x y : V} : Cov (dual L) x y ↔ Cov L y x :=
  ⟨fun h => ⟨h.1, h.2.1.symm, fun z a b => (h.2.2 z b a).symm⟩,
    fun h => ⟨h.1, h.2.1.symm, fun z a b => (h.2.2 z b a).symm⟩⟩

theorem flip_dual {L L' : PartialOrder V} {A : Set V} (h : IsFlipBy L A L') :
    IsFlipBy (dual L) Aᶜ (dual L') := by
  refine ⟨fun x hx y hy hyx => h.1 y (not_not.1 hy) x hx hyx, fun x y => ?_⟩
  change L'.le y x ↔ _
  rw [h.2, ← reflTransGen_swap]
  have : Function.swap (FlipCov L A) = FlipCov (dual L) Aᶜ := by
    funext a b
    simp only [Function.swap, FlipCov, cov_dual, Set.mem_compl_iff, not_not, eq_iff_iff]
    tauto
  rw [this]

theorem polygon_dual {L : PartialOrder V} {m n : ℕ} {x y : V} (h : IsPolygon (dual L) m n x y) :
    IsPolygon L m n y x := by
  obtain ⟨p, q, hm, hn, hP, hQ, hall, hinc⟩ := h
  have chain : ∀ (k : ℕ) (r : ℕ → V), IsCoveringChain (dual L) k r x y →
      IsCoveringChain L k (fun i => r (k - i)) y x := by
    rintro k r ⟨r0, rk, hc⟩
    refine ⟨by simpa using rk, by simpa using r0, fun i hi => ?_⟩
    have := cov_dual.1 (hc (k - (i + 1)) (by omega))
    rwa [show k - (i + 1) + 1 = k - i by omega] at this
  refine ⟨_, _, hm, hn, chain m p hP, chain n q hQ, ?_, ?_⟩
  · intro z h1 h2
    rcases hall z h2 h1 with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
    · exact Or.inl ⟨m - i, by omega, by rw [e]; congr 1; omega⟩
    · exact Or.inr ⟨n - i, by omega, by rw [e]; congr 1; omega⟩
  · intro i j a b c d
    have := hinc (m - i) (n - j) (by omega) (by omega) (by omega) (by omega)
    exact ⟨this.2, this.1⟩

/-- The property of a poset that is left to be checked: it has a greatest element, two distinct
atoms have a join spanning a `(2, m)`-polygon with `0`, dually for coatoms, and every atom and
every coatom belongs to an AC-correspondence. It involves only atoms and coatoms. -/
def AtomData (L : PartialOrder V) : Prop :=
  (∃ i, IsGreatestElt L i) ∧ AtomJoins L ∧ AtomJoins (dual L) ∧
  (∀ a, IsAtomOf L a → ∃ a', IsAC L a a') ∧ (∀ a', IsCoatomOf L a' → ∃ a, IsAC L a a')

/-- `L` is obtained from `L₀` by finitely many flips and has a least element. -/
def Reach (L₀ L : PartialOrder V) : Prop := ReflTransGen IsFlip L₀ L ∧ ∃ z, IsLeastElt L z

theorem reach_flip [Finite V] {L₀ L L' : PartialOrder V} {a : V} (h : Reach L₀ L)
    (ha : IsAtomOf L a) (hF : IsFlipBy L {x | ¬ L.le a x} L') : Reach L₀ L' :=
  ⟨h.1.tail ⟨_, hF⟩, a, least_flip_atom ha hF⟩

theorem ac_set {L : PartialOrder V} {a a' : V} (h : IsAC L a a') :
    {x | L.le x a'} = {x | ¬ L.le a x} := Set.ext h.2.2

/-- If all posets with least element reachable from `L₀` by flips have the property `AtomData`,
then they are polygonal lattices, with polygons having a chain of length `2`, and are locally
mutable. -/
theorem reduction [Finite V] {L₀ : PartialOrder V} (hD : ∀ L, Reach L₀ L → AtomData L)
    {L : PartialOrder V} (hL : Reach L₀ L) :
    IsLatticeOrder L ∧
    (∀ x y z, Cov L z x → Cov L z y → x ≠ y → ∃ j m, IsJoin L x y j ∧ IsPolygon L 2 m z j) ∧
    (∀ x y z, Cov L x z → Cov L y z → x ≠ y → ∃ w m, IsMeet L x y w ∧ IsPolygon L 2 m w z) := by
  have up : ∀ x y z, Cov L z x → Cov L z y → x ≠ y →
      ∃ j m, IsJoin L x y j ∧ IsPolygon L 2 m z j := fun x y z hx hy hne =>
    join_of_covers (Reach L₀) (fun _ h => h.2) (fun _ _ _ h ha hF => reach_flip h ha hF)
      (fun K hK => (hD K hK).2.1) (fun K hK => (hD K hK).1) hL hx hy hne
  have down : ∀ x y z, Cov L x z → Cov L y z → x ≠ y →
      ∃ w m, IsMeet L x y w ∧ IsPolygon L 2 m w z := by
    intro x y z hx hy hne
    obtain ⟨w, m, h1, h2⟩ := join_of_covers (fun K => Reach L₀ (dual K))
      (fun K hK => (hD _ hK).1)
      (by
        intro K K' a' hK ha' hF
        have hco : IsCoatomOf (dual K) a' := by
          obtain ⟨t, ht, hc⟩ := ha'
          exact ⟨t, ht, cov_dual.2 hc⟩
        obtain ⟨a, hac⟩ := (hD _ hK).2.2.2.2 a' hco
        have hF' := flip_dual hF
        have e : {x | ¬ K.le a' x}ᶜ = {x | ¬ (dual K).le a x} := by
          rw [← ac_set hac]
          ext t
          exact not_not
        rw [e] at hF'
        exact reach_flip hK hac.1 hF')
      (fun K hK => (hD _ hK).2.2.1) (fun K hK => hK.2) (L := dual L)
      (by rw [dual_dual]; exact hL)
      (cov_dual.2 hx) (cov_dual.2 hy) hne
    exact ⟨w, m, h1, polygon_dual h2⟩
  refine ⟨fun x y => ⟨?_, ?_⟩, up, down⟩
  · obtain ⟨o, ho⟩ := hL.2
    exact bez L (fun x y z hx hy hne => (up x y z hx hy hne).imp fun j ⟨_, h, _⟩ => h) o x y
      (ho x) (ho y)
  · obtain ⟨i, hi⟩ := (hD L hL).1
    exact bez (dual L) (fun x y z hx hy hne => (down x y z (cov_dual.1 hx) (cov_dual.1 hy)
      hne).imp fun j ⟨_, h, _⟩ => h) i x y (hi x) (hi y)

theorem least_of_lattice [Finite V] [Nonempty V] {L : PartialOrder V} (h : IsLatticeOrder L) :
    ∃ z, IsLeastElt L z := by
  let _ := L
  obtain ⟨m, hm⟩ := (Set.toFinite (Set.univ : Set V)).exists_minimal Set.univ_nonempty
  refine ⟨m, fun x => ?_⟩
  obtain ⟨w, w1, w2, -⟩ := (h m x).2
  exact L.le_trans _ _ _ (hm.2 (Set.mem_univ w) w1) w2

theorem locallyMutable_of_reach [Finite V] {L₀ : PartialOrder V}
    (hD : ∀ L, Reach L₀ L → AtomData L) {L : PartialOrder V} (hL : Reach L₀ L) :
    LocallyMutable L := by
  refine ⟨(reduction hD hL).1, (hD L hL).2.2.2.1, (hD L hL).2.2.2.2, fun a a' hac => ?_⟩
  have hF := isFlipBy_flipOrder (flipPair_atom L a)
  rw [ac_set hac]
  exact ⟨_, hF, (reduction hD (reach_flip hL hac.1 hF)).1⟩

theorem mutable_of_atomData [Finite V] [Nonempty V] {L₀ : PartialOrder V}
    (h₀ : ∃ z, IsLeastElt L₀ z) (hD : ∀ L, Reach L₀ L → AtomData L) : Mutable L₀ := by
  refine ⟨(reduction hD ⟨ReflTransGen.refl, h₀⟩).1, fun L' h => ?_⟩
  have h' : ReflTransGen IsFlip L₀ L' := ReflTransGen.mono (r := IsMutation) (fun _ _ k => k.2.2) _ _ h
  rcases ReflTransGen.cases_tail h with e | ⟨K, _, hK⟩
  · subst e; exact locallyMutable_of_reach hD ⟨ReflTransGen.refl, h₀⟩
  · exact locallyMutable_of_reach hD ⟨h', least_of_lattice hK.2.1⟩

theorem polygonal_of_reach [Finite V] {L₀ : PartialOrder V}
    (hD : ∀ L, Reach L₀ L → AtomData L) {L : PartialOrder V} (hL : Reach L₀ L) : Polygonal L := by
  obtain ⟨_, up, down⟩ := reduction hD hL
  constructor
  · intro x y z j hy hz hne hj
    obtain ⟨j', m, hj', hp⟩ := up y z x hy hz hne
    have : j = j' := L.le_antisymm _ _ (hj.2.2 _ hj'.1 hj'.2.1) (hj'.2.2 _ hj.1 hj.2.1)
    exact this ▸ ⟨2, m, hp⟩
  · intro x y z w hx hy hne hw
    obtain ⟨w', m, hw', hp⟩ := down x y z hx hy hne
    have : w = w' := L.le_antisymm _ _ (hw'.2.2 _ hw.1 hw.2.1) (hw.2.2 _ hw'.1 hw'.2.1)
    exact this ▸ ⟨2, m, hp⟩

end Reduction

/-- The Cambrian order has a least element, the identity of `W`. -/
theorem least_cambrian {n : ℕ} [NeZero n] {M : CoxeterMatrix (Fin n)} {W : Type} [Group W]
    (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n)) (L) (h : IsCambrian cs e L) :
    ∃ z, IsLeastElt L z := by
  have h1 : IsSortable cs e 1 := by
    refine ⟨∅, ⟨⟨by simp [wordProd], by simp⟩, fun Q hQ hne => ?_⟩, by simp⟩
    have := hQ.2
    rw [cs.length_one, Finset.card_eq_zero] at this
    exact absurd this hne
  refine ⟨⟨1, h1⟩, fun x => (h _ _).2 (by simp)⟩

/-- Parts (1) and (2) of the conjecture for one Coxeter system and one orientation, literally as in
`Statement`, follow if every Ordovician order has the property `AtomData`, which involves only atoms and coatoms. This is NOT a proof of the conjecture:
the hypothesis `hD` is not proved here. -/
theorem parts_one_two_of_atomData {n : ℕ} [NeZero n] {M : CoxeterMatrix (Fin n)} {W : Type}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (e : Equiv.Perm (Fin n))
    (hD : ∀ L, IsOrdovician cs e L → AtomData L) :
    ((∀ L, IsOrdovician cs e L → IsLatticeOrder L) ∧ ∀ L, IsCambrian cs e L → Mutable L) ∧
    (∀ L, IsOrdovician cs e L → IsLatticeOrder L →
      (∀ a b z j, IsAtomOf L a → IsAtomOf L b → a ≠ b → IsLeastElt L z → IsJoin L a b j →
        ∃ m, IsPolygon L 2 m z j) ∧ Polygonal L) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro L ⟨L₀, hC, hR⟩
    exact (reduction (L₀ := L₀) (fun K hK => hD K ⟨L₀, hC, hK⟩) hR).1
  · intro L hC
    obtain ⟨z, hz⟩ := least_cambrian cs e L hC
    have : Nonempty {w : W // IsSortable cs e w} := ⟨z⟩
    exact mutable_of_atomData ⟨z, hz⟩ (fun K hK => hD K ⟨L, hC, hK⟩)
  · rintro L ⟨L₀, hC, hR⟩ -
    refine ⟨fun a b z j ha hb hne hz hj => ?_,
      polygonal_of_reach (L₀ := L₀) (fun K hK => hD K ⟨L₀, hC, hK⟩) hR⟩
    obtain ⟨j', m, hj', hp⟩ := (hD L ⟨L₀, hC, hR⟩).2.1 a b z ha hb hne hz
    have : j = j' := L.le_antisymm _ _ (hj.2.2 _ hj'.1 hj'.2.1) (hj'.2.2 _ hj.1 hj.2.1)
    exact this ▸ ⟨m, hp⟩

end Swarm
