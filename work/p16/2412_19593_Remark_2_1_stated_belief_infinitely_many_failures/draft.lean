import Mathlib

/-!
# Odd length on symmetric groups: only finitely many non-unimodal polynomials (statement draft)

Source: N. Chapelier-Laget, J. Fromentin, *A counterexample to a Brenti-Carnevale conjecture*,
arXiv:2412.19593v1, Remark 2.1: "We actually believe that there are infinitely many integers `n`
such that `B_n(q)` is not unimodal."
-/

namespace Swarm

open Polynomial

/-- The odd length `L(w)` of `w ∈ W(A_n) = S_{n+1}` (Lemma 1.1 of the paper): the number of pairs of
positions `i < j` with `w i > w j` and `j - i` odd. -/
def oddLength {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) : ℕ :=
  (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
    p.1 < p.2 ∧ w p.2 < w p.1 ∧ Odd ((p.2 : ℕ) - (p.1 : ℕ))).card

/-- `B_n(q) = ∑_{w ∈ W(A_n)} q^{L(w)}`. -/
noncomputable def B (n : ℕ) : ℕ[X] :=
  ∑ w : Equiv.Perm (Fin (n + 1)), X ^ oddLength w

/-- A polynomial is unimodal if for some `N` its coefficients satisfy `a_i ≤ a_{i+1}` for `i < N`
and `a_{i+1} ≤ a_i` for `i ≥ N`. -/
def IsUnimodal (p : ℕ[X]) : Prop :=
  ∃ N : ℕ, (∀ i < N, p.coeff i ≤ p.coeff (i + 1)) ∧ ∀ i, N ≤ i → p.coeff (i + 1) ≤ p.coeff i

/-- Remark 2.1 of arXiv:2412.19593: there are infinitely many integers `n` such that `B_n(q)` is
not unimodal. -/
def Statement : Prop := {n : ℕ | ¬ IsUnimodal (B n)}.Infinite

/-- To be formalized (Sections 1-8 of the write-up): `B_n` is unimodal for all large `n`. -/
theorem eventually_unimodal : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → IsUnimodal (B n) := by
  sorry

/-- The belief stated in Remark 2.1 is false. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨n₀, h₀⟩ := eventually_unimodal
  obtain ⟨n, hn, hlt⟩ := h.exists_gt n₀
  exact hn (h₀ n hlt.le)

end Swarm
