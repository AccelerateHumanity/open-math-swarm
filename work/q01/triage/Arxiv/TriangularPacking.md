# Erdős–Oler conjecture: `Arxiv.«math.0406252».triangular_packing`

## Formal statement
For k ≥ 2, a finite set P of `Nat.triangular k - 1` = k(k+1)/2 − 1 points of ℝ² with pairwise distances ≥ 1,
contained in the convex hull of three distinct points at mutual distance s, forces k − 1 ≤ s.
The statement is faithful to the source: three distinct vertices force s > 0, k ≥ 2 makes the subtraction harmless,
and k = 2 is covered by `one_le_side`. I found no formalization flaw.

## Finding: resolutions are already posted (status as of 2026-12-25, 07:57 UTC)
No result here is ours. None of these resolutions has a reported peer review.

1. **iimizu/ai-math-results**, `results/2026-12-01-erdos-oler`, release v0.3.0 (published 2026-12-01).
   Claims that for every m ≥ 1 the least side for N = m(m+3)/2 unit-separated points is m. With m = k − 1,
   N = k(k+1)/2 − 1, so this is exactly the target. Computer-assisted: Oler's inequality and Delaunay normalisation
   give two boundary types; the two-wall type is excluded; the three-wall type reduces to 248 local maps
   (236 killed by integer angle certificates, 9 by area, 3 by a hexagon flip and a contact-stress comparison);
   m = 3..8 by finite covering. Its README says that the reduction of all continuous configurations to the finite
   list has not been independently checked, and that there is no Lean proof of the general theorem.
   Read: the README, the HTML audit and the main proof text. NOT checked: the supporting lemma files; programs not run.
2. **G. Wang, J. Yue, X. Zeng, arXiv:2612.21789v1** (2026-12-14), "A proof of the Erdős–Oler conjecture".
   Version 2 withdraws it because the authors found the 1 December proof, not because of a stated error.
   Seen only through search extracts and quotations; arXiv could not be opened.
3. **Lean formalization of (2)** in lefttosolve2/open-math-agents by drdedge and other contributors, as a tree of
   steps `wp-erdos-oler-conjecture.*`. On main at commit e0fb2dbc (2026-12-25 06:46 UTC) there are 101 step proofs and
   55 reductions. Reading the hypotheses of the reductions by script, every leaf has a proof on main except two, both
   under `...R1.H3.R3.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1`: `H1` (pull request #361224) and
   `H2` (pull request #361230). Both pull requests contain or announce proofs and were open when last seen
   (07:27 UTC); neither file was on main at commit b00fed7b (07:56 UTC). So the Lean proof is not complete on main.
   No file of that project was compiled here. A text search found no sorry, axiom or native_decide in the files on main, and
   that each proof file states the hypothesis it is named after.

The root statement there is about unit disks and `optSide`, not about unit-separated points in any triangle.

## Our check that the unit-disk form implies the formal target
`work/q01/lean/Arxiv_math_0406252_TriangularPacking/Bridge.lean` compiles (probe only; axioms propext,
Classical.choice, Quot.sound). It proves: if, for all k ≥ 3, k(k+1)/2 − 1 unit disks in an equilateral triangle of
side a need a ≥ 2(k−1) + 2√3 (the statement called `R1.H3` there), then `triangular_packing` holds.
Argument: write p = u + b(v−u) + c(w−u) with b, c ≥ 0, b + c ≤ 1, and send p to
(2s(b + c/2) + √3, √3·s·c + 1). Distances are exactly doubled, the disk of radius 1 about the image lies in the
standard triangle of side a = 2s + 2√3, and a ≥ 2(k−1) + 2√3 gives s ≥ k − 1.
The case k = 2 is `one_le_side`. This is a conditional statement, not a proof of the target.

## What remains uncertain
- The two missing Lean steps, and an independent build of the whole tree (about 31 MB of Lean source).
- Independent review of either paper proof.

## Sources that could not be opened
arXiv, Zenodo, the Palomar registry, Semantic Scholar, erdosproblems.com. Other public claims seen only through
search extracts (for example a 2025 manuscript by A. H. Sahir, reported elsewhere to have gaps) were not assessed.
