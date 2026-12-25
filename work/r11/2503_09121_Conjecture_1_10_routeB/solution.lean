import Mathlib

namespace Swarm

/-- The restricted sumset `A +_R B = {a + b : a ∈ A, b ∈ B, (a, b) ∉ R}` of finite sets of
integers along a binary relation `R ⊆ A × B` (given as a finite set of pairs). -/
def restrictedSumset (A B : Finset ℤ) (R : Finset (ℤ × ℤ)) : Finset ℤ :=
  ((A ×ˢ B).filter (fun p => p ∉ R)).image (fun p => p.1 + p.2)

/-- The degree of `b` in the relation `R ⊆ A × B`: the number of `a ∈ A` with `(a, b) ∈ R`. -/
def degB (A : Finset ℤ) (R : Finset (ℤ × ℤ)) (b : ℤ) : ℕ :=
  (A.filter (fun a => (a, b) ∈ R)).card

/-- Conjecture 1.10 of M. Ouyang, "On restricted sumsets with bounded degree relations"
(arXiv:2503.09121): for every integer `Δ ≥ 1`, all finite nonempty `A, B ⊆ ℤ` with `|B| ≤ |A|`
and every relation `R ⊆ A × B` whose maximum degree on `B` is at most `Δ`, we have
`|A +_R B| ≥ |A| + |B| - 1 - ⌊5Δ/2⌋`. -/
def Statement : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → B.card ≤ A.card →
    ∀ R : Finset (ℤ × ℤ), R ⊆ A ×ˢ B → (∀ b ∈ B, degB A R b ≤ Δ) →
      (A.card : ℤ) + B.card - 1 - ⌊(5 * Δ : ℚ) / 2⌋ ≤ (restrictedSumset A B R).card

/-- The counterexample set `A = [0,19] \ {1, 8, 9, 18}`. -/
def cA : Finset ℤ := {0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19}

/-- The counterexample set `B = [0,15]`. -/
def cB : Finset ℤ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

/-- The deleted sums. -/
def cS : Finset ℤ := {0, 1, 2, 3, 8, 9, 23, 24, 31, 32, 33, 34}

/-- The relation: `(a, b) ∈ R` iff `a + b` is a deleted sum. -/
def cR : Finset (ℤ × ℤ) := (cA ×ˢ cB).filter (fun p => p.1 + p.2 ∈ cS)

lemma cA_card : cA.card = 16 := by decide
lemma cB_card : cB.card = 16 := by decide
lemma deg_ok : ∀ b ∈ cB, degB cA cR b ≤ 3 := by decide +kernel
lemma sum_card : (restrictedSumset cA cB cR).card = 23 := by decide +kernel

theorem solution : ¬ Statement := by
  intro h
  have := h 3 (by norm_num) cA cB (by decide) (by decide) (by rw [cA_card, cB_card])
    cR (Finset.filter_subset _ _) deg_ok
  rw [cA_card, cB_card, sum_card] at this
  have hf : ⌊((5 * (3 : ℕ) : ℚ)) / 2⌋ = 7 := by norm_num [Int.floor_eq_iff]
  rw [hf] at this
  norm_num at this

end Swarm
