# Green82.green_82: correctness check of the partial claim

Verdict: NOT refuted. The partial statement holds. The target itself is not settled, as the claim says.

## Lower bound (rechecked by hand)
- c_0 in {0,1}, c_j in {0,1,2}: right for a Finset of integers. p(0)=n>0; zeros are symmetric under x -> -x,
  so a lone zero is x=pi, and p>=0 by connectedness (also when there are no zeros).
- Averaging over x_m=pi(2m+1)/2^K: v_2(j)=K gives -1 at every point; v_2(j)<K gives a full geometric sum
  over nontrivial 2^K-th roots of unity, so 0. The average is c_0-S, S>=1. Nonnegativity forces c_0=S=1 and
  p=0 at all 2^K distinct points. At most one zero therefore forces K=0, all j odd, n=c_0+S=2. No gap.
- n=2 needs at least one zero (same argument); n=1 is attained with 0 zeros by {0}.

## Data (recomputed with own code, scratch/verify/g82_sturm.py)
Own Chebyshev recurrence and rational Sturm chain, with the factor t+1 divided out.
- All 13 table sets have the stated cardinality and exactly 0, 1, 2, ..., 2 zeros.
- The listed sets for n=14..29 also have the zero counts in their verify.txt (4 for 14-21, 6 for 22 and 24).
- Exhaustive over all sets with |a|<=6 up to sign: minimum 0 for n=1, 1 for n=2, never below 2 for n=3..13.
- One hand-written self-test in my script was first wrong (I expected 4 zeros for {1,2}; the right count is 3,
  at t=1/2 and t=-1). The test was corrected, not the counting code.

## Formal statement
The Lean definition matches: infimum over card-n Finsets, ncard on [0,1), zero sets finite as p(0)=n>0.
`answer := minZeros` by rfl is trivial and is not claimed.

## Sources
- Fetched and consulted in extract (abstract, introduction, main theorems): arXiv 2407.16075v2 and 2005.01695v3.
  They state the quoted bounds. Their proofs were not checked.
- Read in the clone: PR 5067. The problem and all bounds are `sorry`; only two trivial test lemmas are proved.
- Search extract only: MathWorld. It attributes to Bedert (2026) a slightly more explicit lower bound,
  c lnln N / lnlnln N, consistent with (log log n)^(1-o(1)), and says the order of growth is open.
- Not opened: open-math-agents PR 266605 (not retried; the claim reports access refused), Palomar registry,
  Zenodo, Semantic Scholar. GitHub issue search was rate-limited. Prior resolution is thus not excluded.
