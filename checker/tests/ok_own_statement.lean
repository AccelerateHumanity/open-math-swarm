import Mathlib

namespace Swarm

/-- A natural number is the double of another one. -/
def IsDouble (n : ℕ) : Prop := ∃ m, n = 2 * m

/-- The sum of two doubles is a double. -/
def Statement : Prop := ∀ a b : ℕ, IsDouble a → IsDouble b → IsDouble (a + b)

theorem solution : Statement := by
  rintro a b ⟨m, rfl⟩ ⟨k, rfl⟩
  exact ⟨m + k, by ring⟩

end Swarm
