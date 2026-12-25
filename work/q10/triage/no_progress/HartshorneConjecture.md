# AlgebraicGeometry.Scheme.harthshorne_conjecture (Paper/HartshorneConjecture.lean)

## Formal statement
For n >= 7 and every `𝓕 : VectorBundles ℙ(Fin (n+1); Spec ℂ)` with `𝓕.rank = 2`,
`Nonempty (𝓕.Splitting (Fin 2))`. That means an iso `𝓕.carrier ≅ ∐ (components i).carrier`
in `S.Modules`, where neither component is isomorphic to 𝓕.

## Issue 8549 (sorryAx through a definition)
PR #8550 (dumdave-tech, merged 2026-12-09) fixed this for the file: `Splitting.iso` now takes the coproduct in `S.Modules`.
PR #8940 (Yuguang Tong) proved `hasFiniteCoproductsVectorBundles`.
I checked on the checker's tree with `#print axioms`. The type of the statement and `hasFiniteCoproductsVectorBundles`
use only [propext, Classical.choice, Quot.sound]. No sorryAx remains, so the issue does not settle this statement.
The issue page itself was not reachable (GitHub API refused it). I read the PR text and diff from the local clone.

## Faithfulness
`ℙ(Fin (n+1); Spec ℂ)` is the pullback of Proj of the graded polynomial ring over ULift ℤ, base-changed to Spec ℂ, so it is P^n_ℂ.
A vector bundle is a Zariski-locally free sheaf of modules of constant finite rank.
Suppose a component has rank 0. Then it is the zero sheaf, so the other component is isomorphic to 𝓕 (isos in the induced category are isos of carriers), which `non_trivial` forbids.
So both components are nonzero. Rank is determined by the carrier on the nonempty scheme P^n, so both components are line bundles.
The formal statement is therefore exactly Hartshorne's Conjecture 6.3 (1974): every rank-2 bundle on P^n_ℂ splits when n >= 7.
I found no misformalization.

## Literature (WebSearch extracts only)
I found no resolution.
- Stapleton (arXiv 2001.11075) proves only the torus-equivariant case.
- A 2025 survey and a 2025 Rend. Lincei paper still call the conjecture open.
- A Zenodo upload from 2026-12 treats the complete intersection conjecture, which is a different statement, under strong dimension hypotheses. I saw only a search extract; Zenodo is blocked here.

Sources I could not open: the issue and PR pages through the API (rate limit or access refused), Zenodo, Palomar, MathOverflow.
lefttosolve2/open-math-agents issue 274415 (a review of a variant from MathOverflow 288955, for n >= 5) was seen only as a title. It does not claim a resolution.

## Verdict
no_progress. Tractability 0.
