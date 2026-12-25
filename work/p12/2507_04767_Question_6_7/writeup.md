# Question 6.7 of "Billiards and Hofer's Geometry": the answer is yes

**Source.** M. Berezovik, K. Kliakhandler, Y. Ostrover, L. Polterovich, *Billiards and Hofer's
Geometry*, arXiv:2507.04767 (v3, 16 Oct 2026), Question 6.7.

**Question (verbatim).** Let C be a continuous simple closed plane counterclockwise arc-length
parametrized curve of length 1 bounding a convex set in R^2. Does there exist a sequence of billiard
tables α_i which is Cauchy in d_B-distance and which C^0-converges to C?

A billiard table is a smooth counterclockwise arc-length parametrization γ: R/Z → R^2 of the boundary
of a convex body, of length 1 and positive curvature. d_B(α,β) is the infimum of
∫_0^1 max_q |∂_s γ_s(q)| ds over smooth homotopies γ_s from α to β through billiard tables.

**Verdict.** Yes, for every such C. The complete proof is below and is formalized in `solution.lean`
(accepted by the checker, id `own_arXiv_2507_04767_Question_6_7_285dbc84`; axioms: propext,
Classical.choice, Quot.sound). Known before: polygons (Theorem 4.2 of the paper).

Notation: e(x) = (cos x, sin x) = e^{ix}, and R^2 = C.

## Step 1. The tangent angle

There is a nondecreasing Θ: R → R with Θ(q+1) = Θ(q) + 2π and C' = e(Θ) almost everywhere. So
C(q) = C(0) + ∫_0^q e(Θ), and ∫_0^1 e(Θ) dq = 0.

This is classical. The proof used in the formalization: C is 1-Lipschitz, and |C'| = 1 a.e. because C
is parametrized by arc length. Let x0 be an interior point of the convex body K. Write
C - x0 = |C - x0| e(A) with A continuous. Distinct boundary points lie on distinct rays from x0, so
A(b) ≠ A(a) for a < b < a+1. By connectedness the sign of A(b) - A(a) is constant, and it is positive
because K lies to the left of the tangents. Hence A is increasing, and A(q+1) = A(q) + 2π (a larger
multiple of 2π would repeat a ray within one period). At a point q with |C'(q)| = 1, x0 is strictly to
the left of the tangent, so C'(q) = e(T(q)) with T(q) in (A(q), A(q)+π).

T is nondecreasing. Let a < b be two such points. If A(b) ≥ A(a)+π this is clear, in particular if
b ≥ a+1. Otherwise suppose T(b) < T(a), so A(a) < A(b) < T(b) < T(a) < A(a)+π. The support
inequalities at C(a) and C(b) are, with r = |C(a)-x0| and R = |C(b)-x0|,

    r sin(T(a)-A(a)) ≥ R sin(T(a)-A(b)),    r sin(T(b)-A(a)) ≤ R sin(T(b)-A(b)).

They give sin(T(a)-A(a)) sin(T(b)-A(b)) ≥ sin(T(b)-A(a)) sin(T(a)-A(b)). The difference of the two
sides is -sin(A(b)-A(a)) sin(T(a)-T(b)) < 0, a contradiction. Finally put
Θ(q) = sup{T(d) : d ≤ q}, over the points d where T is defined.

## Step 2. Data (S, p) of a table

Let S: R → R be smooth with S' > 0 and S(φ+2π) = S(φ)+1, and let p: R → C be smooth with
p' = e·S' and p(φ+2π) = p(φ). Let θ = S^{-1}. Then

    γ(q) = p(θ(q)) - p(θ(0)) + c

is a billiard table with γ(0) = c, γ' = e(θ), θ' > 0 and θ(q+1) = θ(q)+2π. Indeed, for fixed a the
function f(q) = det(e(θ(a)), γ(q)-γ(a)) has derivative sin(θ(q)-θ(a)). It vanishes at a and a+1,
first increases and then decreases, so f > 0 on (a, a+1). Hence γ is simple, and it lies in
K = ∩_a {x : det(e(θ(a)), x-γ(a)) ≥ 0}, a convex body with nonempty interior. If x is in ∂K, then
g(a) = det(e(θ(a)), x-γ(a)) has minimum 0 at some a. From g(a) = 0 and g'(a) = 0 one gets x = γ(a),
because θ' > 0. So ∂K is the image of γ. The curvature is θ' > 0.

Such data are closed under convex combinations; the closing condition is linear.

## Step 3. Distance estimate

Let (S_0,p_0), (S_1,p_1) be data, and let γ_0, γ_1 be their tables with the same starting point c. Put

    W = (p_1-p_0) - (S_1-S_0) e.

Then W is 2π-periodic and W' = -i e (S_1-S_0).

Let χ be a smooth nondecreasing function with χ(0) = 0 and χ(1) = 1. Take the tables Γ_s of the data
(1-χ(s))(S_0,p_0) + χ(s)(S_1,p_1), with inverse functions θ_s. The inverse function theorem applied to
(s,φ) ↦ (s,S_s(φ)) shows that θ_s(q), and so Γ, is smooth in (s,q). Differentiating S_s(θ_s(q)) = q
gives S_s'(θ_s) ∂_sθ_s = -χ'(s)(S_1-S_0)(θ_s). Substituting,

    ∂_s Γ_s(q) = χ'(s) [ W(θ_s(q)) - W(θ_s(0)) ].

For q in [0,1] we have 0 ≤ θ_s(q)-θ_s(0) ≤ 2π, so

    d_B(γ_0,γ_1) ≤ sup{ |W(y)-W(x)| : x ≤ y ≤ x+2π } ≤ ∫_0^{2π} |S_1-S_0| dφ.

## Step 4. Smoothing, uniformly in the curve

For 0 ≤ r < 1 let

    E_r(x) = 1/2 + x/(2π) + (1/π) arctan( r sin x / (1 - r cos x) ).

It is smooth, E_r(x+2π) = E_r(x)+1, and E_r' = (1/2π)(1-r²)/(1-2r cos x+r²) > 0 (the Poisson kernel).
For 0 < x < 2π, E_r(x) → 1 as r → 1, because sin x/(1-cos x) = tan(π/2-x/2). Also
|E_r(x) - 1/2 - x/2π| ≤ 1/2. By dominated convergence a(r) := ∫_0^{2π} |E_r-1| dx → 0.

Put Q_r(x) = ∫_0^x E_r' e and

    S_r(φ) = ∫_0^1 E_r(φ-Θ(q)) dq,    p_r(φ) = ∫_0^1 Q_r(φ-Θ(q)) e(Θ(q)) dq.

These are data as in Step 2. Differentiation under the integral gives smoothness, S_r' > 0 and
p_r' = e S_r'. Since Q_r(x+2π) = Q_r(x)+κ_r with a constant κ_r,
p_r(φ+2π) - p_r(φ) = κ_r ∫_0^1 e(Θ) dq = 0. Let α^r be the table with these data and α^r(0) = C(0).

For two parameters r, s the function W of Step 3 equals

    W(φ) = ∫_0^1 R(φ-Θ(q)) e(Θ(q)) dq,   R = (Q_s-Q_r) - (E_s-E_r) e,   R' = -i e (E_s-E_r).

As E_s-E_r is 2π-periodic, |R(y)-R(x)| ≤ ∫_0^{2π}|E_s-E_r| for x ≤ y ≤ x+2π. Therefore

    d_B(α^r, α^s) ≤ ∫_0^{2π} |E_s-E_r| dx ≤ a(r)+a(s),

a bound that does not depend on C. So α_n := α^{r_n}, with r_n = 1-1/(n+1), is Cauchy in d_B.

## Step 5. C^0-convergence to C

Write S_n for the arc-length function of α_n and θ_n = S_n^{-1}. Let q be a continuity point of Θ (all
but countably many q). For every a, since q ↦ E(φ-Θ(q))+q is 1-periodic,

    S_n(φ) = a + ∫_a^{a+1} E_{r_n}(φ-Θ(t)) dt.

*Upper bound.* Let φ > Θ(q) with φ ≤ Θ(q)+π. Pick b > q with Θ(b) < φ, and put η = φ-Θ(b), which is
in (0,2π). For t ≤ b, φ-Θ(t) ≥ η. With a = b-1, S_n(φ) ≥ b-1+E_{r_n}(η) → b > q. So θ_n(q) < φ for
large n.

*Lower bound.* Let φ < Θ(q) with φ ≥ Θ(q)-π. Pick a < q with Θ(a) > φ, and put η = Θ(a)-φ in (0,2π).
Then S_n(φ) ≤ a+E_{r_n}(-η) = a+E_{r_n}(2π-η)-1 → a < q. So θ_n(q) > φ for large n.

Hence θ_n → Θ almost everywhere. For q in [0,1],

    |α_n(q)-C(q)| = |∫_0^q (e(θ_n)-e(Θ))| ≤ ∫_0^1 |e(θ_n)-e(Θ)| dt → 0

by dominated convergence, uniformly in q. ∎

## Consequence

With Theorem 3.1 of the paper (d_H ≤ 4 d_B), the billiard ball maps of the α_n are Cauchy in the Hofer
metric, for every convex curve C. This consequence uses the paper's theorem and is not part of the
formalization. We do not discuss whether the limit is independent of the approximating sequence.

## Formalization

`solution.lean`: `Statement` and `solution : Statement`. The plane is `ℂ` with its Euclidean norm, and
maps on R/Z are 1-periodic functions on `ℝ`. Conventions a reader should compare with the paper:

- arc length is Mathlib's `HasUnitSpeedOn` (the variation on [x,y] is y-x);
- "bounding a convex set" means that the image is the frontier of a compact convex set K with
  nonempty interior;
- "counterclockwise" means that K lies to the left of every tangent vector, wherever one exists;
- positive curvature is det(γ',γ'') > 0;
- d_B takes values in [0,∞], as an infimum over homotopies smooth on [0,1] × R.

`circle_isBilliardTable` shows that the definitions are not vacuous.

## Numerical check

`check.py` integrates the homotopy of Step 3 for a square, a thin rectangle, a triangle and a
200-direction polygonal approximation of a half-disc. In all 8 runs the curves close up and the length
of the homotopy is below the bound of Step 4.

## Prior art and remaining uncertainty

- Several web searches, the trackers copied in the project, and those GitHub queries that were
  answered showed no earlier answer. Some GitHub queries hit a rate limit.
- Zenodo, the Palomar registry and Semantic Scholar could not be opened, so citing papers were not
  checked.
- The question is still open in v3 of the paper. Searched for "Hofer", the 2026 problem list
  arXiv:2602.12896 was not seen to treat it; that list was not read in full.

## References

- arXiv:2507.04767, as above (Definition 2.2, Theorems 3.1 and 4.2, Question 6.7).
- R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory* (background; not consulted).
