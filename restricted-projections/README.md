# A restricted Besicovitch–Federer projection theorem

Let γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2 and ρ_θ(x) = x · γ(θ) for x in R³.

**Theorem** (`RestrictedProjections.ae_hausdorffMeasure_projection_eq_zero`). Let E ⊂ R³ be compact and purely 1-unrectifiable with 0 < H¹(E) < ∞. Then H¹(ρ_θ(E)) = 0 for almost every θ in [0,1).

This answers Problem 5.6 of D. Dąbrowski's *Survey on Favard length and rectifiability* ([arXiv:2610.35502](https://arxiv.org/abs/2610.35502)) in the affirmative. As in the survey, E is purely 1-unrectifiable if it meets every rotated Lipschitz graph in a set of H¹-measure zero.

## Outline of the proof

Write R_t(w) = w₁ cos 2πt + w₂ sin 2πt + w₃ = √2 ρ_t(w), and let μ be H¹ restricted to E.

1. **Good pairs** (`Z_meas`, `Z_null`, `main`). For M = 0, 1, 2, … let Z_M be the set of pairs (x,t) for which the projection of μ has density at most M at x in direction t, and no other point of E within distance 1/(M+1) of x has the same projection. If every Z_M is a null set, the theorem follows. By Fubini it is enough to study a fixed parameter θ₀ around which most parameters are good.
2. **Boosted coordinates** (`R_eq`, `R_root`, `R_lip`). The planes orthogonal to γ(θ) are tangent to a cone preserved by Lorentz maps. In coordinates adapted to an interval of length about s around θ₀, a vector w that is close to a certain plane, relative to a boosted norm N, satisfies R_t(w) = 0 for some t in the interval.
3. **Mass of a cone** (`strip`). A Vitali covering of the bad parameters and the density bound show that such cones have measure at most a small multiple of s² times their radius. The factor s² pays for the distortion of the boosted norm.
4. **Cone lemma** (`cone`). A second Vitali argument on a line, together with pure unrectifiability for points that lie on a Lipschitz graph, bounds the measure of the good points in a ball of the norm N.
5. **Conclusion** (`core`). The good points form a set A with 2 H¹(A) ≤ H¹(A) < ∞, so H¹(A) = 0.

## What is not treated

Other curves of directions, and Problem 5.7 of the survey (projections to planes). The hypothesis H¹(E) > 0 is kept as in the source; the proof does not need it.

## How this was made

The mathematics, the formal statement, the Lean proof and this text were written by AI agents (Claude, Anthropic). Harley Chu directed the project and is responsible for this repository. Other AI agents compared the statement with its source. **No mathematician has reviewed it.**

We searched arXiv, GitHub, Zenodo, the Palomar registry and the web in December 2026 and found no earlier solution. That does not show that none exists. If you know of one, please open an issue at https://github.com/AccelerateHumanity/open-math-swarm.

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The files in this branch are under the Apache License 2.0.
