import Mathlib

namespace Swarm

open Finset

/-- The number of descents of a permutation `w` of `n` letters: the number of positions `i` with a
next position `i + 1` such that `w (i + 1) < w i`. -/
def des {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n => ∃ j : Fin n, (j : ℕ) = (i : ℕ) + 1 ∧ w j < w i).card

/-- The positive Eulerian polynomial `A_n^+(t)`: the sum of `t ^ (des w + 1)` over the even
permutations `w` of `n` letters. -/
noncomputable def APlus (n : ℕ) : Polynomial ℝ :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = 1),
    Polynomial.X ^ (des w + 1)

/-- The negative Eulerian polynomial `A_n^-(t)`: the sum of `t ^ (des w + 1)` over the odd
permutations `w` of `n` letters. -/
noncomputable def AMinus (n : ℕ) : Polynomial ℝ :=
  ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Equiv.Perm.sign w = -1),
    Polynomial.X ^ (des w + 1)

/-- Conjecture 1.3 of Fulman, Kim, Lee and Petersen, "On the joint distribution of descents and
signs of permutations" (arXiv:1910.04258): the polynomials `A_n^+(t)` and `A_n^-(t)` have only real
roots. That is, every complex root of `A_n^+` is real for `n ≥ 1`, and every complex root of
`A_n^-` is real for `n ≥ 2`. -/
def Statement : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, Polynomial.aeval z (APlus n) = 0 → z.im = 0) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ z : ℂ, Polynomial.aeval z (AMinus n) = 0 → z.im = 0)

