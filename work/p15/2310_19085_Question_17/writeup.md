# A continuous weak selection on a closed set that does not extend: the Michael line and the irrationals

**Source.** V. Gutev, *Extension of Hyperspace Selections*, arXiv:2310.19085v2, Question 17: "Let X be a totally disconnected suborderable space. Then, is it true that for every Z ∈ F(X), each continuous weak selection for Z can be extended to a continuous weak selection for X?"

**Conventions.** F(X) is the set of nonempty closed subsets of X. F₂(X) is the set of nonempty subsets with at most two points, with the Vietoris topology. A continuous weak selection for X is a continuous f : F₂(X) → X with f(S) ∈ S. X is suborderable if it embeds in a linearly ordered topological space, and totally disconnected if each point is the intersection of the clopen sets containing it.

**Verdict.** No. The counterexample is the disjoint sum of a Michael line (rationals with their usual neighbourhoods, irrationals isolated) and the irrationals with the usual topology. Checked in Lean.

The same space answers Question 12 (including its ultraparacompact version) and Question 13 of the paper negatively. That part is proved by hand below and is not in the Lean file.

## The space

Let X = {x ∈ ℝ : x < 0, or x > 0 and x irrational}. Negative irrationals are isolated, and all other points have their usual (Euclidean) neighbourhoods in X. So the negative half is a Michael line and the positive half is a copy of the irrationals.

- *X is suborderable.* Let Y be the set of pairs (x,n) ∈ ℝ × ℤ with n = 0 unless x is a negative irrational, ordered lexicographically, with the open interval topology. The map x ↦ (x,0) embeds X in Y. For a negative irrational x, the interval ((x,−1),(x,1)) contains only (x,0). For any other x, only one point of Y has first coordinate x, so intervals around (x,0) contain all points whose first coordinate is close to x.
- *X is totally disconnected.* Let a < b in X. If b > 0, take a rational t > 0 with a < t < b; then t ∉ X, and {w < t} is clopen. If b < 0, take an irrational t with a < t < b; since {t} is open, {w < t} is clopen.

Let Z consist of the negative rationals and the positive irrationals. X \ Z consists of isolated points, so Z is closed.

## The selection g on Z

For distinct a, b ∈ Z define which one is selected from {a,b}:

- a, b of the same sign: the smaller one.
- a < 0 < b: a if sin(π/(a+b)) > 0, and b if sin(π/(a+b)) < 0.

In the second case a is rational and b irrational, so 1/(a+b) is irrational and the sine is not 0. The relation "a is selected from {a,b}" is open in Z × Z, because (a,b) ↦ sin(π/(a+b)) is continuous where a+b ≠ 0. Hence g is a continuous weak selection for Z.

## g does not extend

Suppose f is a continuous weak selection for X extending g. For a negative t ∈ X and a positive b ∈ X write s(t,b) = sin(π/(t+b)). Call (t,b) *good* if s(t,b) > 0 implies f({t,b}) = t, and s(t,b) < 0 implies f({t,b}) = b.

**Step 1.** *For a fixed positive irrational b, the set of t < 0 such that (t,b) is good contains a dense open subset of (−∞,0) in the Euclidean topology.* Let r be a negative rational. Then s(r,b) ≠ 0, and s(t,b) has the same sign for t near r. Since f extends g, (r,b) is good. Since f is continuous at {r,b} and r has Euclidean neighbourhoods in X, f({t,b}) is on the same side of 0 as f({r,b}) for all t near r. So (t,b) is good for all t in a Euclidean neighbourhood of r, and the negative rationals are dense in (−∞,0).

**Step 2.** Let B = {q + √2 : q ∈ ℚ, q + √2 > 0}, a countable set of irrationals dense in (0,∞). By Step 1 and the Baire category theorem there is a negative irrational p such that (p,b) is good for every b ∈ B.

**Step 3.** The point −p is a positive irrational, so −p ∈ X, with Euclidean neighbourhoods. Since f is continuous at {p,−p}, the points f({p,b}) for b ∈ X near −p are either all negative (equal to p) or all positive (equal to b). But every neighbourhood of −p contains b ∈ B with s(p,b) > 0 and b ∈ B with s(p,b) < 0: both {u > 0 : sin(π/u) > 0} and {u > 0 : sin(π/u) < 0} are open and accumulate at 0, and p + B is dense in (p,∞), so it meets both near 0. As (p,b) is good for all b ∈ B, f({p,b}) = p for the former and f({p,b}) = b for the latter. This is a contradiction. ∎

## Consequences for Questions 12 and 13 (by hand, not in Lean)

Question 12 asks whether the extension property holds for every ultranormal, or every ultraparacompact, space with a continuous weak selection. Question 13 asks the same for non-Archimedean spaces with a continuous weak selection. X has a continuous weak selection: S ↦ min S for the order of ℝ, which is continuous because the order relation is open and X → ℝ is continuous. So it is enough to check two properties.

Choose increasing sets D₁ ⊂ D₂ ⊂ …, where Dₙ is a relatively closed discrete subset of ℝ \ {0} consisting of negative irrationals and positive rationals, such that all components of ℝ \ ({0} ∪ Dₙ) have length < 1/n. Let 𝓑ₙ be the family of traces of these components on X. The traces are open in X, each 𝓑ₙ is disjoint and covers Z, and each member of 𝓑ₙ₊₁ lies in a member of 𝓑ₙ.

- *X is non-Archimedean.* The members of all 𝓑ₙ, together with the singletons of negative irrationals, form a base, and any two members are disjoint or nested.
- *X is ultraparacompact* (every open cover has a disjoint open refinement covering X). Given an open cover, assign to z ∈ Z the member of 𝓑ₙ containing z, for the least n for which this member lies in an element of the cover. Two assigned sets are equal or disjoint: if they meet, they are nested, and the smaller, if different, would not have the least n for its point. The points of X not covered by assigned sets are negative irrationals, and we add their singletons. In particular X is ultranormal.

So X, Z and g answer both questions negatively. This does not contradict Theorem 4.3 of the paper, since the Michael line is not metrizable.

## Relation to Question 18

For well-ordered X the extension always exists (`../2310_19085_Question_18`), because there Z is a retract of X. Here it is not.

## Lean

`solution.lean` was accepted by the checker in disproof mode: PASS, id `own_arXiv_2310_19085_Question_17_64e601df`, axioms propext, Classical.choice, Quot.sound. `Statement` is the affirmative form of Question 17 for spaces X in `Type`, with F₂(X) topologized through Mathlib's Vietoris topology on `Set X`; `solution` proves `¬ Statement`. The Lean proof follows the argument above, with X realized as a subspace of Y.

## What remains uncertain

The disproof of Question 17 is formally checked. The consequences for Questions 12 and 13 were checked by hand only. No numerical experiments were run.

Novelty is less certain. It is classical that the rationals in the Michael line behave badly for extension problems: a search extract of arXiv:1108.2695 credits Heath and Lutzer with a closed copy of ℚ in a paracompact space without a continuous extension operator. So a similar answer may have been noted elsewhere. Web searches (extracts only) found none. A GitHub lookup found two items naming the paper (DRMacIver/topology-by-example 47 and 96); these pages could not be opened, but a text search of a local clone of that repository found no treatment of this question. Other GitHub keyword searches were mostly rate limited. Zenodo, Semantic Scholar and the Palomar registry could not be reached, and the journal version of the paper was not opened.

## References

- V. Gutev, Extension of Hyperspace Selections, arXiv:2310.19085 (Questions Answers Gen. Topology 43 (2025)).
- On a theorem of Arvanitakis, arXiv:1108.2695 (seen as a search extract only).
