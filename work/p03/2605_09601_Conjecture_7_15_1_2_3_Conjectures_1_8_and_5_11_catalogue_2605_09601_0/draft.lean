import Mathlib

/-!
Conjecture 7.15 of K. Nagano, "Flip of lattices", arXiv:2605.09601v2 (also Conjectures 1.8, 5.11).
DRAFT: the statement only; the proof (see writeup.md) uses sign-coherence of c-vectors and the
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

end Swarm
