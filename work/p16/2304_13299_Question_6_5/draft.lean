import Mathlib

namespace Swarm

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `c(S)`: the number of connected components of `G - S`, the subgraph of `G` induced
on the complement of `S`. -/
noncomputable def compCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce ((↑S : Set V)ᶜ)).ConnectedComponent

/-- A cut set of `G` (Herzog et al.): `S = ∅`, or removing any single vertex `s` from `S`
strictly decreases the number of components, `c(S \ {s}) < c(S)`. -/
def IsCutSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  S = ∅ ∨ ∀ s ∈ S, compCount G (S.erase s) < compCount G S

/-- `G` is unmixed (its binomial edge ideal `J_G` is unmixed, for connected `G`):
`c(S) = |S| + 1` for every cut set `S`. -/
def Unmixed (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, IsCutSet G S → compCount G S = S.card + 1

/-- Feasible points of LaClair's linear program `LP_{G,Q}` (= `PP_{G,Q}`): nonnegative
weights on the edges, at most `|U| - 1` in total on the edges of `G[U]` for every
`U` with `|U| ≥ 2`, and at most `2` on the edges at each vertex. -/
def LPFeasible (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ x e) ∧
  (∀ U : Finset V, 2 ≤ U.card →
      ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U), x e ≤ (U.card : ℝ) - 1) ∧
  (∀ v : V, ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), x e ≤ 2)

/-- The optimal value `LP_{G,Q}`: the supremum of `∑_e x_e` over feasible points. -/
noncomputable def LPValue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {t | ∃ x, LPFeasible G x ∧ t = ∑ e ∈ G.edgeFinset, x e}

/-- LaClair, "Invariants of binomial edge ideals via linear programs", arXiv:2304.13299,
Question 6.5: if `G` is a connected graph on `n` vertices whose binomial edge ideal is
unmixed and `LP_{G,Q} = n - 1`, is `G` traceable (has a Hamiltonian path)? -/
def Statement : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → Unmixed G → LPValue G = (n : ℝ) - 1 →
      ∃ (u v : Fin n) (p : G.Walk u v), p.IsHamiltonian

theorem solution : Statement := by
  sorry

end Swarm
