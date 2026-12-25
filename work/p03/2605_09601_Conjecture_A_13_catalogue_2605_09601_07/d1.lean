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
