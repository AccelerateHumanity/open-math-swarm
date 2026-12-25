import Mathlib

namespace Swarm

/-- A family `F` of subsets of `Fin n` is *temperate* (Petr–Turek) if every `A ∈ F`
contains at most `|A|` members of `F` as proper subsets. -/
def IsTemperate {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, (F.filter (· ⊂ A)).card ≤ A.card

/-- Conjecture 1.7 of Petr–Turek, "Towards odd-sunflowers: temperate families and lightnings"
(arXiv:2406.18437): for `n = 2k` with `k ≥ 2`, the maximum size of an intersecting temperate
family of subsets of `[n]` is `(1/2) C(2k,k) + C(2k,k+1) + C(2k-1,k+2)`
(i.e. every such family has at most this size, and some such family has exactly this size). -/
def Statement : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ F : Finset (Finset (Fin (2 * k))),
        (F : Set (Finset (Fin (2 * k)))).Intersecting → IsTemperate F →
        F.card ≤ (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)) ∧
    (∃ F : Finset (Finset (Fin (2 * k))),
        (F : Set (Finset (Fin (2 * k)))).Intersecting ∧ IsTemperate F ∧
        F.card = (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2))

theorem solution : Statement := by
  sorry

end Swarm
