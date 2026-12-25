import Mathlib

namespace Swarm

/-- The (n,k,r)-arrangement graph: vertices are ordered k-tuples of distinct elements of an n-set (injections),
two (distinct) tuples being adjacent iff they differ in exactly `r` coordinates. -/
def arrangement (n k r : ℕ) : SimpleGraph (Fin k ↪ Fin n) where
  Adj x y := x ≠ y ∧ (Finset.univ.filter fun i => x i ≠ y i).card = r
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [ne_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Answer to Question 1.1 of arXiv:2407.19745 (Question 5.1 of Yin, Feng, Zhou, Guo), for `n ≥ 3`.
For `k < n`, `(n,k,r) ≠ (4,3,2)`, the automorphisms are the `n! k!` maps acting on entries and positions.
For `k = n`, apart from `r = 3 < n` and `(n,r) = (6,4)`, they are the `2 (n!)^2` maps acting on entries and
positions, possibly composed with inversion. The orders in the exceptional cases are listed. -/
def Statement : Prop :=
  (∀ n k r : ℕ, 3 ≤ n → 2 ≤ r → r ≤ k → k < n → (n, k, r) ≠ (4, 3, 2) →
    Nat.card (arrangement n k r ≃g arrangement n k r) = n.factorial * k.factorial ∧
    ∀ φ : arrangement n k r ≃g arrangement n k r,
      ∃ (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin k)), ∀ x i, φ x i = g (x (h i))) ∧
  (∀ n r : ℕ, 3 ≤ n → 2 ≤ r → r ≤ n → (r = 3 → n = 3) → (n, r) ≠ (6, 4) →
    Nat.card (arrangement n n r ≃g arrangement n n r) = 2 * n.factorial ^ 2 ∧
    ∀ φ : arrangement n n r ≃g arrangement n n r,
      ∃ g h : Equiv.Perm (Fin n),
        (∀ x i, φ x i = g (x (h i))) ∨ (∀ (x : Fin n ↪ Fin n) (i : Fin n), x (g (φ x i)) = h i)) ∧
  (∀ n : ℕ, 5 ≤ n → Nat.card (arrangement n n 3 ≃g arrangement n n 3) = 2 * n.factorial ^ 4) ∧
  Nat.card (arrangement 4 4 3 ≃g arrangement 4 4 3) = 2 * (Nat.factorial 4 ^ 3 * Nat.factorial 3) ^ 2 ∧
  Nat.card (arrangement 4 3 2 ≃g arrangement 4 3 2) = 1728 ∧
  Nat.card (arrangement 6 6 4 ≃g arrangement 6 6 4) = 4 * Nat.factorial 6 ^ 2

/- Proof plan: writeup.md. Needs in Lean: the case r = 1 (Yin et al.), the transposition graph (Ganesan),
the 3-cycle graph (Huang-Huang), and the common-neighbour inequalities of sections 2 and 4. -/
theorem solution : Statement := by
  sorry

end Swarm
