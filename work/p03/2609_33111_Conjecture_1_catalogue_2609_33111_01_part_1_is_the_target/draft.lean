import Mathlib

namespace Swarm

/-- The set `Φ_z` of fixed points of `V_z(s) = ζ(s) exp(z s)`, with the pole `s = 1` of `ζ`
excluded (Mathlib assigns `riemannZeta 1` a junk value, which we never use). -/
def fixedPts (z : ℂ) : Set ℂ := {s : ℂ | s ≠ 1 ∧ riemannZeta s * Complex.exp (z * s) = s}

/-- Conjecture 1, part (1), of B. Brent, "Dynamics of multiples of zeta by exponential
functions" (arXiv:2609.33111): for every complex `z`, the set of imaginary parts of the fixed
points of `s ↦ ζ(s) exp(z s)` is nonempty and unbounded. -/
def Statement : Prop :=
  ∀ z : ℂ, (fixedPts z).Nonempty ∧ ¬ Bornology.IsBounded (Complex.im '' fixedPts z)

/- Proof plan (see writeup.md):
  * `z.im ≠ 0`: Rouché twice. First, `e^w = w/z` has a root `w_k` within `1/2` of
    `2πik + log(2πik/z)` for large `|k|` with `k * z.im > 0`; put `s_k = w_k / z`, so
    `Re s_k → ∞`, `|Im s_k| → ∞`. Second, compare `e^{zs} - s/ζ(s)` with `e^{zs} - s` on the
    circle `|s - s_k| = 1/(2|z|)`, using `|ζ(s) - 1| ≤ 3·2^{-σ}` for `σ ≥ 2`.
  * `z ∈ ℝ`: argument principle for `ζ(s)e^{zs}/s - 1` on `[-2,3]×[T,T']`; the left edge gives
    `T' log(T'/(2πe)) + O(T')` (Stirling), the right edge `O(1)`, the horizontal edges
    `O(log T')` (Jensen / Backlund). Mathlib currently lacks Rouché, the argument principle
    and complex Stirling, so this is left as a draft. -/
theorem solution : Statement := by
  sorry

end Swarm
