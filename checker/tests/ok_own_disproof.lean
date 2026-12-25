import Mathlib

namespace Swarm

/-- Every natural number is at most ten. This is false. -/
def Statement : Prop := ∀ n : ℕ, n ≤ 10

theorem solution : ¬ Statement := fun h => absurd (h 11) (by norm_num)

end Swarm
