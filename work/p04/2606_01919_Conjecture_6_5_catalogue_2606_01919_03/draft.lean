import Mathlib

namespace Swarm

open Polynomial

/-- The Gaussian binomial coefficient `[n; j]_q` as an integer polynomial in `q = X`,
defined by the q-Pascal recursion `[n+1; j+1] = [n; j] + q^(j+1) [n; j+1]`,
with `[n; 0] = 1` and `[0; j+1] = 0`. -/
noncomputable def gaussBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => gaussBinom n j + X ^ (j + 1) * gaussBinom n (j + 1)

/-- Han–Xiong's numerator polynomial (eq. (30) of arXiv:2606.01919):
`H_k(q) = ∑_{l=1}^{⌊k/2⌋} q^{2l(l+1)} [k;2l]_q - ∑_{l=1}^{⌊k/4⌋} q^{l(8l+3)} [k;4l]_q`. -/
noncomputable def H (k : ℕ) : Polynomial ℤ :=
  (∑ l ∈ Finset.Icc 1 (k / 2), X ^ (2 * l * (l + 1)) * gaussBinom k (2 * l)) -
  (∑ l ∈ Finset.Icc 1 (k / 4), X ^ (l * (8 * l + 3)) * gaussBinom k (4 * l))

/-- Conjecture 6.5 of Han–Xiong, "The 1/2-Conjecture for q-Binomial Coefficients with
Fractional Index" (arXiv:2606.01919): for every `k ≥ 19`, every coefficient of `H_k(q)`
is nonnegative. -/
def Statement : Prop :=
  ∀ k : ℕ, 19 ≤ k → ∀ d : ℕ, 0 ≤ (H k).coeff d

theorem solution : Statement := by
  sorry

end Swarm
