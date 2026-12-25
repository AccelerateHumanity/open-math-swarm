# Bárány–Larman colored Tverberg conjecture: no resolution, notes

**Target.** `BaranyLarmanColoredTverbergConjecture.barany_larman_colored_tverberg_conjecture`: for d ≥ 1, r ≥ 1 and any
`C : Fin (d+1) → Fin r → EuclideanSpace ℝ (Fin d)` there are permutations σ_c of `Fin r` and a point x with
x ∈ conv{C_c(σ_c(j)) : c} for every j.

**Verdict.** No progress on the statement. It is a faithful rendering (repeated points allowed; the original follows for them
by compactness). No formalization flaw found.

## Status in the sources read
- Known: d ≤ 2 (Bárány–Larman), r = 2 (Lovász), r+1 prime (Blagojević–Matschke–Ziegler, arXiv:0910.4987),
  r prime (Soberón, arXiv:2609.37876).
- arXiv:2611.41670v2 (M. Blagojević, P. Blagojević, 2 Dec 2026) still lists r = 8, d = 3 as the first open case.
- The direct join scheme cannot help for any r, d: BMZ (Section 4 of arXiv:0910.4987) show that an S_r-equivariant map
  (Δ_{r,r})^{*(d+1)} → S(W_r^{⊕(d+1)}) always exists.
- The indirect route (optimal colored Tverberg with p = r or p = r+1 parts) is false for p = 4, d ≥ 3 even for affine maps
  (Soberón, Section 3). For r = 8 it would need p = 8 or p = 9, neither prime.

## Elementary remark (monotone in d)
If the statement holds for (d+1, r), it holds for (d, r). So for fixed r a counterexample in one dimension gives one in every
higher dimension. No novelty is claimed; compare Lemma 3 of arXiv:2609.37876.

Proof. r = 1 is trivial; let r ≥ 2. Put the given d+1 classes of R^d at height 0 in R^{d+1} and add a class with r−1 points
at height 1 and one point at height −1. Take r rainbow sets with common point x. Each has exactly one new point. A set whose
new point has height 1 gives height(x) ≥ 0; the set whose new point has height −1 gives height(x) ≤ 0. So height(x) = 0, and
in every set the new point has coefficient 0 in the convex combination giving x. Deleting the new points leaves r rainbow
sets of the original classes with common point x. ∎

## Counterexample search, r = 8, d = 3 (heuristic)
Code: `work/q04/scratch/Paper_BaranyLarmanColoredTverbergConjecture/` (`search.cpp`, `hard.cpp`, `show.cpp`, `verify.py`).
An annealing finder looks for a rainbow partition and a common point. `hard.cpp` hill-climbs over 32-point configurations to
make the finder's geometric mean iteration count as large as possible. Moves include clusters and near-collinear points.

| r | seed, run | configurations tried | mean iterations at start | at end (32 fresh runs) |
|---|---|---|---|---|
| 8 | 2, 0 | 7679 | 6281 | 25750 |
| 8 | 2, 1 | 5866 | 3217 | 31603 |
| 8 | 3, 0 | 13791 | 5175 | 24012 |
| 7 (theorem) | 1, 0 | 21207 | 2142 | 10284 |
| 7 (theorem) | 1, 1 | 26349 | 3366 | 13764 |

- Every final configuration had a colored Tverberg partition. For each, five finder outputs were checked in exact rational
  arithmetic to have a common interior point.
- Intermediate configurations were accepted in floating point only (degenerate simplices count as a hit), so a counterexample
  could in principle have been passed over.
- The hardness reached for r = 8 is of the same order as for r = 7, where the conjecture is a theorem. The search shows no
  sign of a counterexample, but it covers a tiny part of the space and is not evidence of much weight.
- The partition count was also minimised exactly for small r, d = 3 (floating-point feasibility tests). Smallest counts of
  ordered partitions with the first class fixed: 1 of 8 (r = 2), 4 of 216 (r = 3), 100 of 13824 (r = 4).
  These are upper bounds for the true minima, from runs of 40 seconds.

## Not checked
GitHub issue and pull request search was rate-limited throughout; Zenodo, the Palomar registry, Semantic Scholar and
erdosproblems.com-type sites were blocked. The local formal-conjectures clone and its pull request branches contain nothing
else on Tverberg.
