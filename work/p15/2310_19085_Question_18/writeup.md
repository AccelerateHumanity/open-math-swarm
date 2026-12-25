# Extending continuous weak selections from closed subsets of omega_1 and omega_1 + 1

**Source.** V. Gutev, *Extension of Hyperspace Selections*, arXiv:2310.19085v2, Question 18: "Let ω₁ ⊂ X ⊂ ω₁ + 1. Then, is it true that for every Z ∈ F(X), each continuous weak selection for Z can be extended to a continuous weak selection for X?"

**Conventions.** F(X) is the set of nonempty closed subsets of X, and F₂(X) the set of nonempty subsets with at most two points, with the relative Vietoris topology. A continuous weak selection for X is a continuous f : F₂(X) → X with f(S) ∈ S. For X as in the question the subspace and order topologies agree (proved in the Lean file).

**Verdict.** Yes. The proof works for every well-ordered set X with the order topology, in particular for every ordinal. Checked in Lean.

**Credit.** The retraction argument for F(Z) (Question 24 of the same paper) is in `../2310_19085_Question_24`, whose write-up already remarked, without a Lean proof, that it covers Question 18. This file supplies the Lean proof and a direct argument.

## Theorem

Let X be a well-ordered set with the order topology, Z ⊂ X nonempty and closed, and g a continuous weak selection for Z. Then g extends to a continuous weak selection for X.

## Proof

All sets (a,b] and (←,b] are open in X, since (←,b] is X or (←,b+1). Let z₀ = min Z and define r : X → Z by r(x) = min{z ∈ Z : z ≥ x} if this set is nonempty, and r(x) = z₀ otherwise. So r(z) = z for z ∈ Z.

**(1)** *For y, z ∈ Z: r(x) ∈ (y,z] iff x ∈ (y,z].* If r(x) ∈ (y,z], then r(x) > z₀, so r(x) is given by the minimum and x ≤ r(x) ≤ z; and x ≤ y would give r(x) ≤ y. Conversely y < x ≤ z gives y < x ≤ r(x) ≤ z.

**(2)** Call z ∈ Z a *limit* if z > z₀ and every a < z has some y ∈ Z with a ≤ y < z. If z is a limit, the sets (y,z], y ∈ Z, y < z, are a neighbourhood base at z in X, and r⁻¹(z) = {z}: if r(x) = z then x ≤ z by (1), and x < z would give y ∈ Z with x ≤ y < z, so r(x) ≤ y < z.

**(3)** *If z ∈ Z is not a limit, {z} is open in Z.* It equals Z ∩ (←,z₀] if z = z₀, and Z ∩ (a,z] for some a < z otherwise.

**(4)** *r is continuous at each x.*
- If x is a limit of Z, use r(x) = x, (1) and (2).
- If x = z₀, r is constant on (←,z₀].
- If x ∈ Z is any other point, take a < x with no y ∈ Z in [a,x); r is constant on (a,x].
- If x ∉ Z is not the least point of X, closedness of Z gives a < x with (a,x] ∩ Z = ∅, and r is constant on (a,x].
- If x is the least point of X, {x} is open.

**Definition of f.** Let f({x}) = x. For x ≠ y let f({x,y}) be the point of {x,y} that r maps to g({r(x),r(y)}) if r(x) ≠ r(y), and min(x,y) if r(x) = r(y). As r fixes Z pointwise, f extends g.

**Continuity.** By the criterion quoted in Section 2 of the paper ([41, Theorem 3.1] there), it is enough to find, for x ≠ y with f({x,y}) = x, open U ∋ x and V ∋ y with u ≠ v and f({u,v}) = u for all u ∈ U, v ∈ V.

- *r(x) ≠ r(y).* Then g({r(x),r(y)}) = r(x), so by continuity of g there are disjoint open U' ∋ r(x), V' ∋ r(y) in Z with g({u',v'}) = u' for u' ∈ U', v' ∈ V'. Take U = r⁻¹(U'), V = r⁻¹(V').
- *r(x) = r(y) = z.* Then x < y, and the fibre C = r⁻¹(z) has two points, so z is not a limit by (2), and C is open by (3) and (4). Take U = C ∩ (←,x] and V = C ∩ (x,→). For u ∈ U, v ∈ V we have r(u) = r(v) and u < v, so f({u,v}) = u. ∎

For Question 18, X is ω₁ or ω₁ + 1.

## Lean

`solution.lean` was accepted by the checker: PASS, id `own_arXiv_2310_19085_Question_18_0277cb02`, axioms propext, Classical.choice, Quot.sound. `Statement` ranges over all sets X of ordinals with Iio ω₁ ⊆ X ⊆ Iic ω₁ with the subspace topology; F₂(X) has the topology induced from Mathlib's Vietoris topology on `Set X`. The theorem `extension` is the general well-ordered case. The Lean proof does not use the criterion from [41]: it uses the single formula f(S) = min(S ∩ r⁻¹(g(r(S)))), which is the same f, and checks Vietoris continuity directly.

## What remains uncertain

The mathematics is formally checked; novelty is less certain. The argument is short, so an earlier or folklore answer is possible. GitHub issues and pull requests naming the paper: two (DRMacIver/topology-by-example 47 and 96; the pages could not be opened, but a clone of the repository of 24 December 2026 was searched: it uses other results of the paper and does not treat Question 18). GitHub keyword searches failed (rate limit). Web searches (extracts only) found no earlier answer. Zenodo, Semantic Scholar and the Palomar registry could not be reached, and the journal version was not opened. No numerical experiments were run.

## References

- V. Gutev, Extension of Hyperspace Selections, arXiv:2310.19085 (Questions Answers Gen. Topology 43 (2025)).
- [41] is the numbering of that paper's bibliography, cited here through the paper only.
