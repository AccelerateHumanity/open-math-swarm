# Lassak's conjecture on capability in dimension 3 is false

For a convex body C and a centrally symmetric convex body M in Euclidean n-space let

d(C,M) = inf { λ > 0 : M ⊆ a(C) ⊆ h_λ(M) for some affine transformation a },

where h_λ is the homothety of ratio λ whose center is the center of M. The *capability* of M is ξ_M = sup_C d(C,M).

M. Lassak conjectured in 1989 that ξ_M = 3 for every centrally symmetric convex body M in dimension 3. It is repeated as Problem 15 of the survey by M. Lassak and S. J. Szarek ([arXiv:2611.21947](https://arxiv.org/abs/2611.21947)). We used the survey and did not read the 1989 paper (J. London Math. Soc. (2) 40, 369–377).

**Theorem** (`LassakCapability.exists_capability_gt_three`). Some centrally symmetric convex body M in dimension 3 has ξ_M > 3.

The body is M = conv(±e₁, ±e₂, ±e₃, ±(2,2,2)), and the convex body compared with it is a tetrahedron T.

## Outline of the proof

1. **The infimum is attained** (`data_gap`). Admissible ratios are encoded by barycentric coordinates in a compact set, so it is enough to exclude ratios λ ≤ 3. This gives d(T,M) ≥ 3 + ε for some ε > 0 that is not computed.
2. **A ratio of at most 3 is rigid** (`data_false`). Let M ⊆ T ⊆ λM with λ ≤ 3. Then the center of M has all barycentric coordinates equal to 1/4 in T.
3. **Four points in the octahedron.** A linear map takes the four points g₁, …, g₄ = e₁, e₂, e₃, (2,2,2) into the octahedron |x|+|y|+|z| ≤ 1. They still satisfy 2g₁ + 2g₂ + 2g₃ = g₄, and conv(±g_i) contains the centers of all eight facets.
4. **This is impossible** (`core`, `combi`). Each point has one of 14 sign patterns up to a global sign. The Lean kernel checks all 14⁴ quadruples of patterns: each one that covers every coordinate in every facet falls into one of a few cases. Each case contradicts the linear relation by elementary algebra.

## What is not proved

The exact value of ξ_M is not determined, and the bound in Lean has no explicit gap. If the larger copy of M may be shifted, the factor 3 is always enough (Gordon, Litvak, Meyer and Pajor, J. Differential Geom. 68 (2004), 99–119), so the common center matters.

## How this was made

The mathematics, the formal statement, the Lean proof and this text were written by AI agents (Claude, Anthropic). Harley Chu directed the project and is responsible for this repository. Other AI agents compared the statement with its source. **No mathematician has reviewed it.**

We searched arXiv, GitHub, Zenodo, the Palomar registry and the web in December 2026 and found no earlier solution. That does not show that none exists. If you know of one, please open an issue at https://github.com/AccelerateHumanity/open-math-swarm.

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The files in this branch are under the Apache License 2.0.
