import Mathlib

namespace Swarm

/-- `G` is generically `d`-rigid: some affinely spanning placement in `ℝ^d` is infinitesimally rigid, i.e. every
velocity assignment that preserves the edge lengths to first order preserves all distances to first order.
(For `d + 1 ≤ n` this is the rank condition of Asimow and Roth.) -/
def GenericallyRigid {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin d), affineSpan ℝ (Set.range p) = ⊤ ∧
    ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i j, G.Adj i j → inner ℝ (p i - p j) (u i - u j) = 0) →
      ∀ i j, inner ℝ (p i - p j) (u i - u j) = 0

/-- `G` is Maxwell-sharp: the largest `d ≤ n - 1` for which `G` is generically `d`-rigid equals the largest
`d ≤ n - 1` with `d n - (d+1 choose 2) ≤ |E(G)|`. -/
def MaxwellSharp {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ d : ℕ, IsGreatest {d : ℕ | d + 1 ≤ n ∧ GenericallyRigid G d} d ∧
    IsGreatest {d : ℕ | d + 1 ≤ n ∧ d * n ≤ G.edgeSet.ncard + (d + 1).choose 2} d

/-- Conjecture 1.3 of arXiv:2609.05058: every `k`-regular `n`-vertex graph with `k ≥ (3n-6)/4` is Maxwell-sharp. -/
def Statement : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 0 < n → G.IsRegularOfDegree k →
    3 * n ≤ 4 * k + 6 → MaxwellSharp G

end Swarm
