import Mathlib

/-!
Draft for arXiv:2610.23633, Problem 6.16, case m = 2.

Problem 6.16 asks, for q ≥ 3 and m ≥ 2, whether there is an MSRD system of dimension
m + 1 over F_{q^m} with profile (m, …, m) consisting of q blocks.  For m = 2 this means:
q two-dimensional F_q-subspaces U_1, …, U_q of F_{q^2}^3 spanning F_{q^2}^3 over F_{q^2}
such that every F_{q^2}-hyperplane H satisfies  ∑_i dim_{F_q}(U_i ∩ H) ≤ 2.

Claimed (see writeup.md): for m = 2 such a system exists iff q = 3.
Below: the statement of the negative half (q ≥ 4) only; the proof (which uses the
classification of flocks of the Miquelian inversive plane) is not formalised.
-/

namespace Swarm

open Module

/-- An MSRD system of dimension 3 over `K` (with `[K : F] = 2`) with profile `(2, …, 2)`
and `t` blocks: `t` two-dimensional `F`-subspaces of `K³` whose `K`-span is `K³` and such
that every `K`-hyperplane `H` (a `K`-subspace of dimension 2) satisfies
`∑ i, dim_F (U i ∩ H) ≤ 2` (condition (5) of the paper with k = 3). -/
def IsMSRDSystem32 (F K : Type) [Field F] [Field K] [Algebra F K] (t : ℕ)
    (U : Fin t → Submodule F (Fin 3 → K)) : Prop :=
  (∀ i, finrank F (U i) = 2) ∧
  Submodule.span K (⋃ i, (U i : Set (Fin 3 → K))) = ⊤ ∧
  ∀ H : Submodule K (Fin 3 → K), finrank K H = 2 →
    ∑ i, finrank F ↥(U i ⊓ H.restrictScalars F) ≤ 2

/-- Problem 6.16 of arXiv:2610.23633 for m = 2 and q ≥ 4 (negative answer):
if `F ⊆ K` are finite fields with `|F| = q ≥ 4` and `[K : F] = 2`, there is no MSRD system
of dimension 3 over `K` with profile `(2, …, 2)` consisting of `q` blocks. -/
def Statement : Prop :=
  ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K],
    4 ≤ Fintype.card F → finrank F K = 2 →
    ¬ ∃ U : Fin (Fintype.card F) → Submodule F (Fin 3 → K),
      IsMSRDSystem32 F K (Fintype.card F) U

theorem solution : Statement := by
  sorry

end Swarm
