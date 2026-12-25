import Mathlib

namespace Swarm

open MeasureTheory Filter

/-- The finite interval `V ∩ [-n, n]` of integers. -/
noncomputable def box (V : Set ℤ) (n : ℕ) : Finset ℤ := by
  classical exact (Finset.Icc (-(n : ℤ)) n).filter (· ∈ V)

/-- All edges (unordered pairs of distinct vertices) of a finite vertex set. -/
def edges (A : Finset ℤ) : Finset (Sym2 ℤ) := A.sym2.filter (fun e => ¬ e.IsDiag)

/-- The length `|i - j|` of the edge `ij`. -/
def len (e : Sym2 ℤ) : ℕ :=
  Sym2.lift ⟨fun i j => (i - j).natAbs, fun i j => by
    show (i - j).natAbs = (j - i).natAbs
    omega⟩ e

/-- The graph on the vertex set `A` with edge set `E`. -/
def graphOn (A : Finset ℤ) (E : Set (Sym2 ℤ)) : SimpleGraph A :=
  (SimpleGraph.fromEdgeSet E).induce (A : Set ℤ)

/-- The FK-Ising weight `2 ^ ω(G) * ∏_{ij ∈ G} (exp (β |i-j|^{-2}) - 1)` of the graph `G` with
vertex set `A` and edge set `E`, where `ω(G)` is the number of connected components. -/
noncomputable def weight (β : ℝ) (A : Finset ℤ) (E : Finset (Sym2 ℤ)) : ℝ :=
  2 ^ Nat.card (graphOn A (E : Set (Sym2 ℤ))).ConnectedComponent *
    ∏ e ∈ E, (Real.exp (β * ((len e : ℝ) ^ 2)⁻¹) - 1)

/-- The probability, under the free FK-Ising measure on the finite vertex set `A`, that all
edges of `F` are open. -/
noncomputable def openProb (β : ℝ) (A : Finset ℤ) (F : Finset (Sym2 ℤ)) : ℝ :=
  (∑ E ∈ (edges A).powerset with F ⊆ E, weight β A E) / ∑ E ∈ (edges A).powerset, weight β A E

/-- `μ`, a probability measure on edge configurations, is the free FK-Ising measure on `V`: the
weak limit of the finite measures on `V ∩ [-n, n]`. The events "all edges of `F` are open",
`F` finite, determine a law on configurations and its weak convergence. -/
def IsFreeFK (β : ℝ) (V : Set ℤ) (μ : Measure (Sym2 ℤ → Prop)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ F : Finset (Sym2 ℤ),
    Tendsto (fun n => openProb β (box V n) F) atTop (nhds (μ {g | ∀ e ∈ F, g e}).toReal)

/-- The event that the graph has an infinite connected component. -/
def Perc : Set (Sym2 ℤ → Prop) :=
  {g | ∃ x : ℤ, {y : ℤ | (SimpleGraph.fromEdgeSet {e | g e}).Reachable x y}.Infinite}

/-- The critical inverse temperature `sup {β ≥ 0 : ν_β^V (Perc) = 0}`, in the extended reals. -/
noncomputable def betaC (V : Set ℤ) : EReal :=
  sSup {b : EReal | ∃ β : ℝ, b = β ∧ 0 ≤ β ∧ ∃ μ, IsFreeFK β V μ ∧ μ Perc = 0}

/-- Problem 1 of Berger, Johansson and Öberg, arXiv:2512.17451, positive answer: for the Dyson
model with exponent `α = 2` the critical inverse temperatures of the half-line `{0, 1, 2, ...}`
and of the full line coincide. -/
def Statement : Prop := betaC {x : ℤ | 0 ≤ x} = betaC Set.univ

-- Not proved here. A proof on paper is in writeup.md; it has not been formalized.

end Swarm
