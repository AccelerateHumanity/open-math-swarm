import Mathlib

namespace Swarm

open Finset

/-- `part l i` is the part `λ_{i+1}` of the partition `λ = (λ_1 ≥ λ_2 ≥ ...)`
(indices start at `0` in Lean), with value `0` beyond the number of parts. -/
def part {n : ℕ} (l : n.Partition) (i : ℕ) : ℕ :=
  (l.parts.sort (· ≥ ·)).getD i 0

/-- Sugimoto's `Ψ(λ) = C(l(λ), 2) + ∑_i (i - 1) λ_i + ∑_j λ'_j λ'_{j+1}`, where `l(λ)` is the number
of parts and `λ'` is the conjugate partition. With indices starting at `0`, the factor
`i - 1` becomes `i`. The last sum runs over `j < n`; all its other terms vanish. -/
def Psi {n : ℕ} (l : n.Partition) : ℕ :=
  (Multiset.card l.parts).choose 2 + ∑ i ∈ range (Multiset.card l.parts), i * part l i
    + ∑ j ∈ range n, part l.conjugate j * part l.conjugate (j + 1)

def allParts (n : ℕ) : List (List ℕ) := go n n n where
  go : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _, _ => []
  | f+1, r+1, m => ((List.range (min (r+1) m)).map (·+1)).flatMap fun a => (go f (r+1-a) a).map (a :: ·)
#eval (List.range 11).map fun n =>
  let L := (allParts n).map fun l => if h : (l : Multiset ℕ).sum = n then Psi (Nat.Partition.ofSums n l h) else 1000000
  (n, L.length * n.choose 2, L.sum)
#eval (List.range 7).map fun n => (n, Fintype.card n.Partition, ∑ l : n.Partition, Psi l)
#eval (allParts 5).map fun l => if h : (l : Multiset ℕ).sum = 5 then (l, 10 - (Psi (Nat.Partition.ofSums 5 l h) : ℤ)) else (l, 999)
end Swarm
