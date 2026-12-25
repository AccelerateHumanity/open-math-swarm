import Mathlib

/-!
# Clique number of the difference subgroup graph and solvability

Source: A. Das, A. Mandal, L. Sarkar, "The Difference Subgroup Graph of a Finite Group",
arXiv:2511.04411, Section 7, open issue 5.
-/

namespace Swarm

open scoped Pointwise

/-- The difference subgroup graph `D(G)` (Definition 1.2 of the paper): its vertices are the
non-trivial proper subgroups of `G`, and two distinct vertices `H`, `K` are adjacent when
`⟨H, K⟩ = G` and the product set `HK` is not all of `G`. -/
def diffGraph (G : Type) [Group G] : SimpleGraph {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} where
  Adj H K := H ≠ K ∧ H.1 ⊔ K.1 = ⊤ ∧ (H.1 : Set G) * (K.1 : Set G) ≠ Set.univ
  symm := ⟨by
    rintro H K ⟨h1, h2, h3⟩
    refine ⟨h1.symm, by rwa [sup_comm], fun h => h3 ?_⟩
    have := congrArg (·⁻¹) h
    simpa [mul_inv_rev] using this⟩
  loopless := ⟨fun H h => h.1 rfl⟩

/-- arXiv:2511.04411, Section 7, open issue 5: for a finite group `G`, if the clique number of the
difference subgroup graph `D(G)` is at most `15`, then `G` is solvable. -/
def Statement : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (diffGraph G).cliqueNum ≤ 15 → Group.IsSolvable G

