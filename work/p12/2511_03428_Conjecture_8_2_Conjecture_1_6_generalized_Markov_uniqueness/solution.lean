import Mathlib

namespace Swarm

/-- The generalized Markov equation of Gyoda–Matsushita with parameters
`λ₁ λ₂ λ₃ ∈ ℤ≥0`:
`X₁² + X₂² + X₃² + λ₃ X₁X₂ + λ₁ X₂X₃ + λ₂ X₃X₁ = (3 + λ₁ + λ₂ + λ₃) X₁X₂X₃`. -/
def GenMarkov (l₁ l₂ l₃ : ℕ) (x₁ x₂ x₃ : ℤ) : Prop :=
  x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + (l₃ : ℤ) * x₁ * x₂ + (l₁ : ℤ) * x₂ * x₃ + (l₂ : ℤ) * x₃ * x₁
    = (3 + (l₁ : ℤ) + l₂ + l₃) * x₁ * x₂ * x₃

/-- Generalized Markov uniqueness conjecture (Chen–Jia, arXiv:2511.03428,
Conjecture 8.2 = Conjecture 1.6): for all `λ₁ λ₂ λ₃ ∈ ℤ≥0`, if `(a,b,c)` and
`(a,b',c')` are two positive integer solutions of the generalized Markov equation
with `a ≥ b ≥ c` and `a ≥ b' ≥ c'`, then `b = b'` and `c = c'`. -/
def Statement : Prop :=
  ∀ (l₁ l₂ l₃ : ℕ) (a b c b' c' : ℤ),
    0 < a → 0 < b → 0 < c → 0 < b' → 0 < c' →
    GenMarkov l₁ l₂ l₃ a b c → GenMarkov l₁ l₂ l₃ a b' c' →
    a ≥ b → b ≥ c → a ≥ b' → b' ≥ c' →
    b = b' ∧ c = c'

/-- Counterexample: for `(λ₁, λ₂, λ₃) = (2, 0, 4)` both `(1849, 386, 1)` and
`(1849, 37, 6)` are ordered positive solutions. -/
theorem solution : ¬ Statement := by
  intro h
  have := h 2 0 4 1849 386 1 37 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by unfold GenMarkov; norm_num) (by unfold GenMarkov; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

end Swarm
