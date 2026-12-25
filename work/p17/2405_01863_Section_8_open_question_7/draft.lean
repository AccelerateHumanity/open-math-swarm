import Mathlib

namespace Swarm

/-- A walk (given by its list of vertices) is *alternating* for the 2-colouring of the edges of a
complete graph whose red edges are the edges of `R` and whose blue edges are the edges of the
complement `Rᶜ`: any two consecutive edges have different colours. -/
def IsAlternating {V : Type} (R : SimpleGraph V) (l : List V) : Prop :=
  ∀ (i : ℕ) (h : i + 2 < l.length),
    (R.Adj (l[i]'(by omega)) (l[i + 1]'(by omega)) ↔ ¬ R.Adj (l[i + 1]'(by omega)) (l[i + 2]'h))

/-- Gregor, Hoang, Merino, Micka, "Generating all invertible matrices by row operations",
arXiv:2405.01863, Section 8, open question (7).  For every 2-colouring of the edges of the complete
graph on `2n+1` vertices (red = edges of `R`, blue = edges of `Rᶜ`) such that every vertex is
incident with exactly `n` red and exactly `n` blue edges, any two distinct vertices are the ends of
an alternating Hamilton path (a Hamilton path of the complete graph `⊤`). -/
def Statement : Prop :=
  ∀ (n : ℕ) (R : SimpleGraph (Fin (2 * n + 1))),
    (∀ v, (R.neighborSet v).ncard = n ∧ (Rᶜ.neighborSet v).ncard = n) →
    ∀ x y : Fin (2 * n + 1), x ≠ y →
      ∃ p : (⊤ : SimpleGraph (Fin (2 * n + 1))).Walk x y,
        p.IsHamiltonian ∧ IsAlternating R p.support

theorem solution : Statement := by
  sorry

end Swarm
