import Mathlib

namespace Swarm

open CoxeterSystem

variable {B : Type} {W : Type} [Group W]

/-- The bilinear form of the geometric representation on `B →₀ ℝ`:
`(α_i, α_j) = -cos (π / M i j)`. An infinite entry is `0` in Mathlib, and then `π / 0 = 0`
gives the usual value `-1`. -/
noncomputable def form (M : CoxeterMatrix B) (v w : B →₀ ℝ) : ℝ :=
  v.sum fun i a => w.sum fun j b => a * b * (-Real.cos (Real.pi / (M i j : ℝ)))

/-- The simple root `α_i`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ := Finsupp.single i 1

/-- The simple reflection `v ↦ v - 2 (α_i, v) α_i` of the geometric representation. -/
noncomputable def sigma (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - (2 * form M (simpleRoot i) v) • simpleRoot i

/-- The action of a word `i₁ i₂ ⋯ i_k` on `V`, i.e. `σ_{i₁} (σ_{i₂} (⋯ (σ_{i_k} v)))`.
It depends only on the element of `W` that the word represents. -/
noncomputable def act (M : CoxeterMatrix B) (ω : List B) (v : B →₀ ℝ) : B →₀ ℝ :=
  ω.foldr (sigma M) v

/-- The positive roots: vectors `w (α_i)` with nonnegative coordinates. -/
def PosRoot (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {v | (∃ (ω : List B) (i : B), v = act M ω (simpleRoot i)) ∧ ∀ j, 0 ≤ v j}

/-- `t` is the reflection `s_α` of the root `α = w (α_i)`, i.e. `t = w s_i w⁻¹`. -/
def IsReflOf {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (α : B →₀ ℝ) (t : W) : Prop :=
  ∃ (ω : List B) (i : B), α = act M ω (simpleRoot i) ∧
    t = cs.wordProd ω * cs.simple i * (cs.wordProd ω)⁻¹

/-- `Φ_w = Φ⁺ ∩ w (Φ⁻)`: the positive roots `α` such that `w⁻¹ α` is negative
(the reversed word represents `w⁻¹`). -/
def Phi {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : Set (B →₀ ℝ) :=
  {α | α ∈ PosRoot M ∧ ∃ ω : List B, cs.wordProd ω = w ∧ -(act M ω.reverse α) ∈ PosRoot M}

/-- A set of positive roots is 2-closed if it contains every positive root that is a
nonnegative combination of two of its members. -/
def TwoClosed (M : CoxeterMatrix B) (A : Set (B →₀ ℝ)) : Prop :=
  ∀ α ∈ A, ∀ β ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • α + b • β ∈ PosRoot M → a • α + b • β ∈ A

/-- The palindromic Bruhat preclosure of a set `A` of positive roots: the positive roots `β`
whose reflection is a product `t₁ t₂ ⋯ t_m` of reflections of roots in `A`, with
`t_r = t_{m+1-r}` and strictly increasing lengths of the prefixes. -/
def Pbr {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {β | β ∈ PosRoot M ∧ ∃ L : List W, IsReflOf cs β L.prod ∧ L.Palindrome ∧
    (∀ t ∈ L, ∃ α ∈ A, IsReflOf cs α t) ∧
    ∀ r < L.length, cs.length (L.take r).prod < cs.length (L.take (r + 1)).prod}

/-- Conjecture 4.3 of M. Y. Lim, "On inversion sets of joins in weak Bruhat order"
(arXiv:2609.25395): for a finite Coxeter group `W` and `u, w ∈ W`, the palindromic Bruhat
preclosure of `Φ_u ∪ Φ_w` is 2-closed. -/
def Statement : Prop :=
  ∀ (B W : Type) [Finite B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (u w : W), TwoClosed M (Pbr cs (Phi cs u ∪ Phi cs w))

theorem solution : Statement := by
  sorry

end Swarm
