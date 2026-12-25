import Mathlib

namespace Swarm

/-- A caterpillar: a finite tree whose vertices of degree at least 2 (the nonleaf vertices)
all lie on one path. -/
def IsCaterpillar {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsTree ∧ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, 2 ≤ G.degree w → w ∈ p.support

/-- `G` and `H` have the same `m`-deck: the multisets of isomorphism types of induced subgraphs
on `m` vertices agree, i.e. there is a bijection between the `m`-element vertex sets that
matches isomorphic induced subgraphs. -/
def SameDeck {V W : Type} (m : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : {s : Finset V // s.card = m} ≃ {t : Finset W // t.card = m},
    ∀ s, Nonempty (G.induce (s.1 : Set V) ≃g H.induce ((f s).1 : Set W))

/-- Kostochka, Qu, Ritter, West, arXiv:2511.23309, remark after Theorem 1.4: when `n ≥ 6` and
`m > n/2` (and `m ≤ n`, so that an `m`-deck exists), every `n`-vertex caterpillar is
reconstructible from its `m`-deck among all `n`-vertex graphs. -/
def Statement : Prop :=
  ∀ (n m : ℕ), 6 ≤ n → n < 2 * m → m ≤ n →
    ∀ (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsCaterpillar G → SameDeck m G H → Nonempty (G ≃g H)

theorem solution : Statement := by
  sorry

end Swarm
