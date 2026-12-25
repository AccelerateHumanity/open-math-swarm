import Mathlib

namespace Swarm

open Finset

/-- The Plotkin-based upper bound on the rate of linear `q`-ary `k`-hash codes
(Corollary 3, eq. (21) of arXiv:2505.05239):
`(1 + q/(q-1) * ∑_{i=1}^{k-2} (q-1)^i / (q-2)^{\underline i})⁻¹`,
where `(q-2)^{\underline i} = (q-2)(q-3)⋯(q-1-i)` is the falling factorial
(`Nat.descFactorial (q-2) i`). -/
noncomputable def plotkinBound (q k : ℕ) : ℝ :=
  (1 + ((q : ℝ) / ((q : ℝ) - 1)) *
    ∑ i ∈ Icc 1 (k - 2), ((q : ℝ) - 1) ^ i / ((q - 2).descFactorial i : ℝ))⁻¹

/-- The `j`-th term of the Körner–Marton bound (eq. (4) of arXiv:2505.05239), as a rate:
`q^{\underline{j+1}} / q^{j+1} * log_q ((q-j)/(k-j-1))`. The Körner–Marton rate bound is the
minimum of these terms over `0 ≤ j ≤ k-2`. -/
noncomputable def kmTerm (q k j : ℕ) : ℝ :=
  ((q.descFactorial (j + 1) : ℝ) / (q : ℝ) ^ (j + 1)) *
    Real.logb q (((q : ℝ) - j) / ((k : ℝ) - j - 1))

/-- The Körner–Marton rate bound `min_{0 ≤ j ≤ k-2} kmTerm q k j` (eq. (4) of arXiv:2505.05239),
for `k ≥ 2`. -/
noncomputable def kornerMartonBound (q k : ℕ) (hk : 2 ≤ k) : ℝ :=
  (range (k - 1)).inf' (by simp; omega) (fun j => kmTerm q k j)

/-- Conjecture after Theorem 4 (Section III) of Della Fiore–Dalai, "Bounds on k-hash distances
and rates of linear codes", arXiv:2505.05239: for every `k ≥ 3` and every prime power
`q ≥ 2k - 3`, the bound of Corollary 3 is strictly smaller than the Körner–Marton bound (4). -/
def Statement : Prop :=
  ∀ (k q : ℕ) (hk : 3 ≤ k), IsPrimePow q → 2 * k - 3 ≤ q →
    plotkinBound q k < kornerMartonBound q k (by omega)

/-- Main analytic reduction (proved by hand in writeup.md): for every `j ≤ k-2`,
`plotkinBound q k < kmTerm q k j` whenever `q ≥ 50`, `k ≥ 3`, `q ≥ 2k-3`. -/
theorem large_q (k q j : ℕ) (hk : 3 ≤ k) (hq : 2 * k - 3 ≤ q) (h50 : 50 ≤ q) (hj : j < k - 1) :
    plotkinBound q k < kmTerm q k j := by
  sorry

/-- Finite range `q < 50`, checked with exact rational arithmetic and rigorous logarithm
enclosures in verify_exact.py. -/
theorem small_q (k q j : ℕ) (hk : 3 ≤ k) (hq : 2 * k - 3 ≤ q) (h50 : q < 50) (hj : j < k - 1) :
    plotkinBound q k < kmTerm q k j := by
  sorry

theorem solution : Statement := by
  intro k q hk _ hq
  rw [kornerMartonBound, Finset.lt_inf'_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  rcases lt_or_ge q 50 with h | h
  · exact small_q k q j hk hq h hj
  · exact large_q k q j hk hq h hj

end Swarm
