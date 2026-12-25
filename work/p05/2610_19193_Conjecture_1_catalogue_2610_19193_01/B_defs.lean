open Set Filter

/-- An axis-parallel rectangle with natural number side lengths: `(x, y)` is its lower left corner,
`w` its width and `h` its height.  (Only the sides are required to be integers.) -/
structure Rect where
  /-- abscissa of the lower left corner -/
  x : ℝ
  /-- ordinate of the lower left corner -/
  y : ℝ
  /-- width -/
  w : ℕ
  /-- height -/
  h : ℕ

/-- The closed region of the plane covered by a rectangle. -/
def Rect.region (r : Rect) : Set (ℝ × ℝ) := Icc r.x (r.x + r.w) ×ˢ Icc r.y (r.y + r.h)

/-- The area of a rectangle. -/
def Rect.area (r : Rect) : ℕ := r.w * r.h

/-- Two rectangles are congruent when they have the same side lengths, possibly after a rotation by
a right angle. -/
def Rect.Congruent (r s : Rect) : Prop := (r.w = s.w ∧ r.h = s.h) ∨ (r.w = s.h ∧ r.h = s.w)

/-- `R` is a Mondrian partition of the `n × n` square `[0, n] × [0, n]` into `k` rectangles: the
rectangles have positive integer sides, they cover exactly the square, their interiors are pairwise
disjoint, and they are pairwise noncongruent. -/
structure IsMondrian {k : ℕ} (n : ℕ) (R : Fin k → Rect) : Prop where
  pos : ∀ i, 0 < (R i).w ∧ 0 < (R i).h
  cover : ⋃ i, (R i).region = Icc (0 : ℝ) n ×ˢ Icc (0 : ℝ) n
  disjoint : ∀ i j, i ≠ j → Disjoint (interior (R i).region) (interior (R j).region)
  noncongruent : ∀ i j, i ≠ j → ¬ (R i).Congruent (R j)

/-- The defect of a family of rectangles: the largest area minus the smallest area. -/
noncomputable def defect {k : ℕ} (R : Fin k → Rect) : ℕ := (⨆ i, (R i).area) - ⨅ i, (R i).area

/-- The minimum defect over all Mondrian partitions of the `n × n` square into exactly `k`
rectangles (`⊤` if there is no such partition). -/
noncomputable def minDefect (k n : ℕ) : ℕ∞ :=
  ⨅ (R : Fin k → Rect) (_ : IsMondrian n R), (defect R : ℕ∞)

/-- Conjecture 1 of C. O'Kuhn and F. Slaughter, *A Bounded-Defect Construction for the Mondrian Art
Problem*, arXiv:2610.19193: for partitions of the `n × n` square into seven pairwise noncongruent
integer-sided rectangles, the minimum defect `M(n)` satisfies `liminf_{n → ∞} M(n) = 280`. -/
def Statement : Prop := liminf (fun n : ℕ => minDefect 7 n) atTop = 280

