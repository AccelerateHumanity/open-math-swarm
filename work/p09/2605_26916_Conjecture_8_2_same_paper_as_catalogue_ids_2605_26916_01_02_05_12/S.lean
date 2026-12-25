
section statement
open Classical in
/-- The preorder polytope `Q_τ ⊆ ℝ^E` of a preorder `τ` on a finite set `E`: all `x` with `x_e ≥ 0` for `e ∈ E`
and `∑_{e ∈ I} x_e ≤ |I|` for every order ideal (lower set) `I` of `τ`. -/
def preorderPolytope (E : Type) [Fintype E] [Preorder E] : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ I : LowerSet E, ∑ e with e ∈ I, x e ≤ (#{e : E | e ∈ I} : ℝ)}

/-- The set `P_τ` of lattice points of `Q_τ`. -/
def LatticePoset (E : Type) [Fintype E] [Preorder E] : Type :=
  {a : E → ℤ // (fun e => (a e : ℝ)) ∈ preorderPolytope E}

/-- `P_τ` is ordered componentwise. -/
instance (E : Type) [Fintype E] [Preorder E] : PartialOrder (LatticePoset E) :=
  inferInstanceAs (PartialOrder {a : E → ℤ // (fun e => (a e : ℝ)) ∈ preorderPolytope E})

open Classical in
/-- The `M`-triangle `M_P(x, y) = ∑_{a ≤ b} μ_P(a, b) x^ρ(a) y^ρ(b)` of a finite graded poset `P`, where `μ_P` is the
Möbius function and `ρ` the rank function (`grade`: minimal elements have rank `0`, and the rank increases
by one along covering relations). The variables `x`, `y` are `X 0`, `X 1`. -/
noncomputable def mTriangle (P : Type) [PartialOrder P] [Fintype P] [GradeMinOrder ℕ P] :
    MvPolynomial (Fin 2) ℤ :=
  letI : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  ∑ p : P × P with p.1 ≤ p.2,
    C (IncidenceAlgebra.mu ℤ p.1 p.2) * X 0 ^ (grade ℕ p.1) * X 1 ^ (grade ℕ p.2)

/-- The field `ℚ(x, y)`, as the fraction field of `ℤ[x, y]`. -/
abbrev Rat2 : Type := FractionRing (MvPolynomial (Fin 2) ℤ)

/-- The variable `x` of `ℚ(x, y)`. -/
noncomputable def xx : Rat2 := algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (X 0)

/-- The variable `y` of `ℚ(x, y)`. -/
noncomputable def yy : Rat2 := algebraMap (MvPolynomial (Fin 2) ℤ) Rat2 (X 1)

/-- The transmutation `f((1 - y) / (1 - x y), 1 - x y)` of a polynomial `f(x, y)`, an element of `ℚ(x, y)`. -/
noncomputable def transmute (f : MvPolynomial (Fin 2) ℤ) : Rat2 :=
  aeval ![(1 - yy) / (1 - xx * yy), 1 - xx * yy] f

end statement
