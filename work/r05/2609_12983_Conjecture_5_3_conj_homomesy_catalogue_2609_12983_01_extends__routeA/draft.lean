import Mathlib

/-! DRAFT.  `Statement` is complete.  `solution` and the lemma `promotion_core` still contain `sorry`.
The informal proof is in `writeup.md` (same folder). -/

namespace Swarm

/-- A lattice path is a list of unit steps: `true` = north, `false` = east.
`IsPath a b w`: `w` goes from `(0,0)` to `(b,a)` and stays weakly above the segment joining these
points.  With `ν` the lowest lattice path weakly above the segment, these are exactly the lattice
paths with the endpoints of `ν` that stay weakly above `ν` (the `ν`-Dyck paths). -/
def IsPath (a b : ℕ) (w : List Bool) : Prop :=
  w.count true = a ∧ w.count false = b ∧
    ∀ p : List Bool, p <+: w → a * p.count false ≤ b * p.count true

/-- The set of `(a,b)`-rational Dyck paths. -/
abbrev Path (a b : ℕ) : Type := {w : List Bool // IsPath a b w}

/-- `ν_i` for `1 ≤ i ≤ a`: the number of east steps of `ν` directly after its `i`-th north step, where
`ν = N E^{ν_1} N E^{ν_2} ⋯ N E^{ν_a}` is the lowest path weakly above the segment
from `(0,0)` to `(b,a)` (at height `i` it runs to the abscissa `⌊b i / a⌋`). -/
def nu (a b i : ℕ) : ℕ := b * i / a - b * (i - 1) / a

/-- The `δ`-altitude of the end point of an initial part `p` of a path: each east step lowers it
by `1`, the `i`-th north step raises it by `δ i` (`i = 1, 2, …`). -/
def alt (δ : ℕ → ℕ) (p : List Bool) : ℤ :=
  (∑ i ∈ Finset.range (p.count true), (δ (i + 1) : ℤ)) - p.count false

/-- `w'` is a `δ`-rotation of `w`: `w = u E q r`, where `q` starts with a north step (so that there
is a valley between `E` and `q`), the end of `q` is the next point after the valley with the
`δ`-altitude of the valley, and `w' = u q E r`. -/
def Rot (δ : ℕ → ℕ) (w w' : List Bool) : Prop :=
  ∃ u q r : List Bool, w = u ++ false :: (true :: q ++ r) ∧ w' = u ++ (true :: q ++ false :: r) ∧
    alt δ (u ++ false :: true :: q) = alt δ (u ++ [false]) ∧
    ∀ q₁ : List Bool, q₁ <+: q → q₁ ≠ q →
      alt δ (u ++ false :: true :: q₁) ≠ alt δ (u ++ [false])

/-- The order of `Tam_δ(ν)`: the reflexive transitive closure of `δ`-rotation. -/
def Le {a b : ℕ} (δ : ℕ → ℕ) : Path a b → Path a b → Prop :=
  Relation.ReflTransGen fun x y => Rot δ x.1 y.1

/-- `y` is covered by `x`. -/
def Cov {a b : ℕ} (δ : ℕ → ℕ) (y x : Path a b) : Prop :=
  Le δ y x ∧ y ≠ x ∧ ∀ z, Le δ y z → Le δ z x → z = y ∨ z = x

/-- `x` is the join `j ∨ y`. -/
def IsJoin {a b : ℕ} (δ : ℕ → ℕ) (j y x : Path a b) : Prop :=
  Le δ j x ∧ Le δ y x ∧ ∀ z, Le δ j z → Le δ y z → Le δ x z

/-- `j` is the label of the cover relation `y ⋖ x`: the least `j` with `j ∨ y = x`. -/
def IsLabel {a b : ℕ} (δ : ℕ → ℕ) (y x j : Path a b) : Prop :=
  IsJoin δ j y x ∧ ∀ k, IsJoin δ k y x → Le δ j k

/-- `D(x)`: the labels of the covers `y ⋖ x`. -/
def downLabels {a b : ℕ} (δ : ℕ → ℕ) (x : Path a b) : Set (Path a b) :=
  {j | ∃ y, Cov δ y x ∧ IsLabel δ y x j}

/-- `U(x)`: the labels of the covers `x ⋖ z`. -/
def upLabels {a b : ℕ} (δ : ℕ → ℕ) (x : Path a b) : Set (Path a b) :=
  {j | ∃ z, Cov δ x z ∧ IsLabel δ x z j}

/-- `R` is rowmotion: the bijection with `U(x) = D(R x)`. -/
def IsRow {a b : ℕ} (δ : ℕ → ℕ) (R : Path a b → Path a b) : Prop :=
  Function.Bijective R ∧ ∀ x, upLabels δ x = downLabels δ (R x)

/-- The down-degree: the number of elements covered by `x`. -/
noncomputable def ddeg {a b : ℕ} (δ : ℕ → ℕ) (x : Path a b) : ℕ := {y | Cov δ y x}.ncard

/-- The orbit of `x` under `R` (all lattices here are finite, so forward iterates suffice). -/
def orbit {a b : ℕ} (R : Path a b → Path a b) (x : Path a b) : Set (Path a b) :=
  {y | ∃ k : ℕ, y = R^[k] x}

/-- Conjecture 5.3 of Adenbaum, Barnard, Ceballos, Chenevière, Defant, Hopkins, Müller, Rubey and
Striker, "Invariance of rowmotion for variants of the Tamari lattice" (arXiv:2609.12983), extending
Conjecture 5.16 of Defant and Lin (arXiv:2208.10464): for coprime `0 < a < b` and every increment
vector `δ` (`δ_i ≤ ν_i`), rowmotion on the `(a,b)`-rational alt Tamari lattice `Tam_δ(ν)` exists, and
on every orbit of it the average of the down-degree is `(a-1)(b-1)/(a+b-1)`. -/
def Statement : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Nat.Coprime a b →
    ∀ δ : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ a → δ i ≤ nu a b i) →
      (∃ R : Path a b → Path a b, IsRow δ R) ∧
      ∀ R : Path a b → Path a b, IsRow δ R → ∀ x : Path a b,
        (∑ᶠ y ∈ orbit R x, (ddeg δ y : ℚ)) / ((orbit R x).ncard : ℚ)
          = ((a : ℚ) - 1) * ((b : ℚ) - 1) / ((a : ℚ) + (b : ℚ) - 1)

/-- Promotion of a path that starts with a north step.  `pro a b n e w` handles the remaining word
`w` after the carried north step; `n`, `e` count the steps already passed.  The first east step that
would cross the line through `(0,1)` parallel to the diagonal becomes north, and an east step is
put at the end.  The second component is the number of raises (north steps after that point). -/
def pro (a b : ℕ) : ℕ → ℕ → List Bool → List Bool × ℕ
  | _, _, [] => ([], 0)
  | n, e, true :: w => let r := pro a b (n + 1) e w; (true :: r.1, r.2)
  | n, e, false :: w =>
      if b * n < a * (e + 1) then (true :: w ++ [false], w.count true)
      else let r := pro a b n (e + 1) w; (false :: r.1, r.2)

/-- Promotion with its number of raises, on a whole path. -/
def Pro (a b : ℕ) (w : List Bool) : List Bool × ℕ := pro a b 0 0 w.tail

example : Pro 2 3 [true, true, false, false, false] = ([true, false, true, false, false], 0) := by
  decide
example : Pro 2 3 [true, false, true, false, false] = ([true, true, false, false, false], 1) := by
  decide

/-- Steps 3 and 4 of the write-up: `a+b-1` promotions give the identity and `(a-1)(b-1)` raises. -/
theorem promotion_core (a b : ℕ) (ha : 0 < a) (hab : a < b) (hc : Nat.Coprime a b)
    (w : List Bool) (hw : IsPath a b w) :
    (fun v => (Pro a b v).1)^[a + b - 1] w = w ∧
    ∑ k ∈ Finset.range (a + b - 1), (Pro a b ((fun v => (Pro a b v).1)^[k] w)).2
      = (a - 1) * (b - 1) := by
  sorry

theorem solution : Statement := by
  sorry

end Swarm
