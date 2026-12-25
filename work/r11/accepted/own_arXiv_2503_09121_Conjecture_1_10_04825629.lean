import Mathlib

namespace Swarm

/-- The restricted sumset `A +_R B = {a + b : a ∈ A, b ∈ B, (a, b) ∉ R}` (Definition 1.1 of
arXiv:2503.09121); `R` is the set of forbidden pairs. -/
def restrictedSumset (A B : Finset ℤ) (R : Finset (ℤ × ℤ)) : Finset ℤ :=
  ((A ×ˢ B).filter fun x => x ∉ R).image fun x => x.1 + x.2

/-- The degree of `b` in the relation `R ⊆ A × B`: the number of `a ∈ A` with `(a, b) ∈ R`. -/
def degreeOnB (A : Finset ℤ) (R : Finset (ℤ × ℤ)) (b : ℤ) : ℕ :=
  (A.filter fun a => (a, b) ∈ R).card

/-- Conjecture 1.10 of M. Ouyang, "On restricted sumsets with bounded degree relations"
(arXiv:2503.09121): let `Δ ≥ 1` be an integer, let `A, B` be finite nonempty sets of integers with
`|B| ≤ |A|`, and let `R ⊆ A × B` be a binary relation in which every `b ∈ B` has degree at most `Δ`.
Then `|A +_R B| ≥ |A| + |B| - 1 - ⌊5Δ/2⌋`. (The inequality is stated in `ℤ`, so there is no
truncated subtraction.) -/
def Statement : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → B.card ≤ A.card →
    ∀ R : Finset (ℤ × ℤ), R ⊆ A ×ˢ B → (∀ b ∈ B, degreeOnB A R b ≤ Δ) →
      (A.card : ℤ) + B.card - 1 - ⌊(5 * Δ : ℚ) / 2⌋ ≤ ((restrictedSumset A B R).card : ℤ)

/-- The set `A` of the counterexample: 15 integers. -/
def exA : Finset ℤ := {0, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18}

/-- The set `B = {0, ..., 14}` of the counterexample. -/
def exB : Finset ℤ := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14}

/-- The twelve sums that are removed. -/
def exS : Finset ℤ := {0, 1, 2, 3, 9, 10, 23, 24, 29, 30, 31, 32}

/-- The relation of the counterexample: all pairs whose sum is one of the twelve removed sums. -/
def exR : Finset (ℤ × ℤ) := (exA ×ˢ exB).filter fun x => x.1 + x.2 ∈ exS

/-- Conjecture 1.10 is false: for `Δ = 3` the sets above have `|A| = |B| = 15` and
`|A +_R B| = 21 < 22 = 15 + 15 - 1 - 7`. -/
theorem solution : ¬ Statement := by
  intro h
  have hdeg : ∀ b ∈ exB, degreeOnB exA exR b ≤ 3 := by decide +kernel
  have hcard : (restrictedSumset exA exB exR).card = 21 := by decide +kernel
  have hA : exA.card = 15 := by decide +kernel
  have hB : exB.card = 15 := by decide +kernel
  have key := h 3 (by norm_num) exA exB ⟨0, by decide +kernel⟩ ⟨0, by decide +kernel⟩
    (by rw [hA, hB]) exR (Finset.filter_subset _ _) hdeg
  have hf : ⌊(5 * ((3 : ℕ) : ℚ)) / 2⌋ = 7 := by
    rw [Int.floor_eq_iff]; norm_num
  rw [hf, hcard, hA, hB] at key
  norm_num at key

end Swarm
