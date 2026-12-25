import Mathlib

namespace Swarm

def F {R : Type*} [CommRing R] (x : R) : ℕ → R × R
  | 0 => (1, 1)
  | n + 1 => ((F x n).2, (F x n).2 - x * (F x n).1)

example : ∀ x : ZMod 7, F x 336 = (1, 1) := by decide +kernel

example : ∀ r < 336, (Function.Injective (fun x : ZMod 7 => (F x r).1) ↔ (r = 2 ∨ r = 3 ∨ r = 170)) := by
  decide +kernel

end Swarm
