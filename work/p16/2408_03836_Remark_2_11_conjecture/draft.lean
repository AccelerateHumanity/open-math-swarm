import Mathlib

namespace Swarm

/-- `G n` is defined by `(1 + √2)^n = G n + F n * √2`; it satisfies
`G 0 = 1`, `G 1 = 1`, `G (n+2) = 2 * G (n+1) + G n` (OEIS A001333: 1, 1, 3, 7, 17, 41, ...). -/
def G : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (n + 2) => 2 * G (n + 1) + G n

/-- `F n` is the coefficient of `√2` in `(1 + √2)^n` (the Pell numbers 0, 1, 2, 5, 12, ...). -/
def F : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * F (n + 1) + F n

/-- Qi–Stokes, arXiv:2408.03836, Remark 2.11: the equation `G n = p ^ r` has no solution
with `p` an odd prime and `r ≥ 2`. -/
def Statement : Prop :=
  ∀ n p r : ℕ, p.Prime → p ≠ 2 → 2 ≤ r → G n ≠ (p : ℤ) ^ r

/-- The defining recurrences give `(1+√2)^(n+1) = (1+√2)^n (1+√2)`. -/
lemma GF_succ (n : ℕ) : G (n + 1) = G n + 2 * F n ∧ F (n + 1) = G n + F n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [G, F]
    | 1, _ => simp [G, F]
    | (m + 2), ih =>
      obtain ⟨h1, h2⟩ := ih (m + 1) (by omega)
      obtain ⟨h3, h4⟩ := ih m (by omega)
      constructor
      · show 2 * G (m + 2) + G (m + 1) = G (m + 2) + 2 * F (m + 2)
        simp only [G, F] at *
        linarith
      · show 2 * F (m + 2) + F (m + 1) = G (m + 2) + F (m + 2)
        simp only [G, F] at *
        linarith

/-- The norm identity `G n ^ 2 - 2 F n ^ 2 = (-1)^n`. -/
lemma pell (n : ℕ) : G n ^ 2 - 2 * F n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp [G, F]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := GF_succ n
    rw [h1, h2, pow_succ]
    linear_combination (-1 : ℤ) * ih

/-- Odd `n`: a solution gives `p^(2r) + 1 = 2 F^2`. Excluding this needs the theorem of
Darmon–Merel / Bennett–Skinner on `x^m + y^m = 2 z^2` (`m ≥ 4`), not in Mathlib. -/
lemma odd_reduction (n p r : ℕ) (hn : Odd n) (h : G n = (p : ℤ) ^ r) :
    ((p : ℤ) ^ r) ^ 2 + 1 = 2 * F n ^ 2 := by
  have := pell n
  rw [hn.neg_one_pow, h] at this
  linarith

theorem solution : Statement := by
  sorry

end Swarm
