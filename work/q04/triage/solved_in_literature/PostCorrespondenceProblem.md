# Wikipedia/PostCorrespondenceProblem.lean: pcp_four_decidable, pcp_three_decidable

## Formal statements
```
def HasPCPSolution (pairs : List (List Bool × List Bool)) : Prop :=
  ∃ idx : List ℕ, idx ≠ [] ∧ (∀ i ∈ idx, i < pairs.length) ∧
    (idx.flatMap fun i => (pairs.getD i ([], [])).1) = (idx.flatMap fun i => (pairs.getD i ([], [])).2)
def HasFixedSizePCPSolution (n : ℕ) pairs := pairs.length = n ∧ HasPCPSolution pairs
theorem pcp_three_decidable : ComputablePred (HasFixedSizePCPSolution 3)
theorem pcp_four_decidable  : ComputablePred (HasFixedSizePCPSolution 4)
```
No formalization flaw found: these are the standard binary PCP(n) problems (index lists over valid indices,
repetitions allowed, empty words allowed), and ComputablePred is the right notion.

## pcp_four_decidable: settled (negatively) in the literature
V. Halava and V. Salo, "The Post Correspondence Problem with Four Pairs", arXiv:2612.09469 (v2, 10 Dec 2026),
Theorem 1: PCP(4) is undecidable over the binary alphabet. I read the paper text (fetched from arXiv bulk copy):
abstract, introduction, and the statement and outline of the proof (Sections 2-4); I did not check the proof in detail.

Companion Lean 4.35.0 development: https://github.com/vosalo/PCP4 (cloned and read; NOT built here).
It depends on Halava's PCP(5) Lean companion (Zenodo 10.5281/zenodo.24778217, could not be opened from this machine).
Its endpoint `PCP4.indexed_ordinary_four_solvable_not_computable` (file PCP4Undecidable.lean) states
```
def IndexedBinaryMatch (ps : List (List Bool × List Bool)) : Prop :=
  ∃ indices : List (Fin ps.length), indices ≠ [] ∧
    indices.flatMap (fun i => (ps.get i).1) = indices.flatMap (fun i => (ps.get i).2)
theorem indexed_ordinary_four_solvable_not_computable :
    ¬ ComputablePred (fun ps => ps.length = 4 ∧ IndexedBinaryMatch ps)
```
(also `ordinary_four_solvable_not_computable` with a list-of-chosen-pairs witness). This predicate is pointwise
equivalent to `HasFixedSizePCPSolution 4` (map ℕ-indices < length to Fin and back; getD agrees with get on valid
indices), so it proves `¬ pcp_four_decidable`. Its recorded verification.log shows the axioms
[propext, Classical.choice, Quot.sound] only. So the formal statement pcp_four_decidable is FALSE
(as an open "question" statement, the answer is "no").

Not done: porting into the FC checker (Lean 4.36, 4566 lines + the external PCP5 companion) — long; left for others.

## pcp_three_decidable: still open
Sources reached (Halava-Salo 2026 introduction, Wikipedia extract, searches) show no resolution of PCP(3) for the
finite problem. A 2026 preprint (preprints.org 202612.1798, only search extract seen) concerns the infinite PCP
with three pairs, a different problem. Tractability 0-1.

## Sources not opened
Zenodo, Palomar registry, GitHub issue search (rate limited), preprints.org.
