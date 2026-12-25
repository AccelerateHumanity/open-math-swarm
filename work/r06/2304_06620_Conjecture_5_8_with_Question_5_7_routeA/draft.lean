import Mathlib

namespace Swarm

/-- The condition of Question 5.7 of arXiv:2304.06620 on two integer sequences
`C 0, …, C p` and `R 0, …, R p`: for all `i, j`, either
(i) `C i + R j mod e` is a member of both sequences, or
(ii) `C i - R j mod e` is a member of `C` and `R j - C i mod e` is a member of `R`. -/
def NoUncoverableCell (e : ℤ) (p : ℕ) (C R : Fin (p + 1) → ℤ) : Prop :=
  ∀ i j : Fin (p + 1),
    ((C i + R j) % e ∈ Set.range C ∧ (C i + R j) % e ∈ Set.range R) ∨
    ((C i - R j) % e ∈ Set.range C ∧ (R j - C i) % e ∈ Set.range R)

/-- Conjecture 5.8 (with Question 5.7) of Karandikar and Dutta, arXiv:2304.06620.
Let `e ≥ p ≥ 2`, `0 = C 0 < ⋯ < C p = e`, `0 = R 0 < ⋯ < R p = e` satisfy the condition of
Question 5.7. If `p` is odd then `C i = R i` and `C i + R (p - i) = e` for all `i`.
If `p` is even then at least one of these two symmetries holds. -/
def Statement : Prop :=
  ∀ (p : ℕ) (e : ℤ), 2 ≤ p → (p : ℤ) ≤ e → ∀ C R : Fin (p + 1) → ℤ,
    StrictMono C → StrictMono R →
    C 0 = 0 → C (Fin.last p) = e → R 0 = 0 → R (Fin.last p) = e →
    NoUncoverableCell e p C R →
    (Odd p → (∀ i, C i = R i) ∧ (∀ i, C i + R i.rev = e)) ∧
    (Even p → (∀ i, C i = R i) ∨ (∀ i, C i + R i.rev = e))

/-- Open. Proved on paper only for prime `e`, and for some prime powers with `p` odd. -/
theorem solution : Statement := by
  sorry

end Swarm
