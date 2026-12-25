# The 4N bound for the span of the genus-one bracket (arXiv:2606.13161, Conjecture 8)

**Verdict: already solved.** The bound is a special case of a theorem of Boden, Karimi and Sikora that predates the conjecture. No novelty is claimed here.

## Statement
Source: A. Omelchenko, *Exhaustive Generation of Genus-One Knot and Link Diagrams via Maps on the Torus*, arXiv:2606.13161, Conjecture 8.
Let D be a genus-one knot diagram with N crossings, that is, a crossing assignment on a cellularly embedded 4-regular map on the torus T. Put

<D>(a,x) = sum_s a^{A(s)-B(s)} (-a^2-a^{-2})^{gamma(s)} x^{delta(s)},  X_D = (-a)^{-3w(D)} <D>,

where gamma and delta count contractible and essential state circles. Conjecture: span_a(X_D) <= 4N.
The paper reports the bound for knots and links with 3 <= N <= 8.

## Where it is proved
H. U. Boden, H. Karimi, A. S. Sikora, *Adequate links in thickened surfaces and the generalized Tait conjectures*, arXiv:2008.09895v3 (13 January 2022). Numbering is that of v3.

* Formula (3): [D]_Sigma = sum_S A^{a(S)-b(S)} delta^{t(S)} S^, where delta = -A^2-A^{-2}, t(S) is the number of contractible loops and S^ is the multicurve of essential loops.
* After Corollary 5: Psi sends a multicurve mu to z^{|mu|}, and span Psi([D]) <= span [D]. With A = a and z = x, Psi([D]_T) is exactly <D>(a,x).
* Theorem 13(i): span([D]_Sigma) <= 4c(D) + 4|D| - 2r(D) for every link diagram, where |D| is the number of connected components of the diagram and r(D) = rank(H_1(D;Z/2) -> H_1(Sigma;Z/2)).

A cellularly embedded diagram on T is connected and H_1(D) -> H_1(T) is onto, so |D| = 1, r(D) = 2 and the bound is 4N + 4 - 4 = 4N. Multiplication by (-a)^{-3w} does not change the span. The same holds for links, for every N.

Conventions: the paper calls a state circle contractible when its edge vector is a mod 2 boundary. For simple closed curves on T this is the same as being contractible, since an essential one has a primitive, hence nonzero mod 2, class.

Earlier related result: Boden and Karimi, arXiv:1908.06453, Lemma 2.10(b), gives k(S) + k(S*) <= n + 2 - 2g for a state S, its dual S* and a cellularly embedded diagram, where k(S) = dim ker(H_1(S) -> H_1(Sigma)). Their bracket weights k(S), not the number t(S) of contractible circles: on the torus k = t + max(delta - 1, 0), up to the coefficient field. So their span theorem concerns a different polynomial, but t <= k and the lemma still gives the inequality needed below.

## Short direct proof in the paper's own terms (for checking)
Edge vectors are taken in C_1 = F_2^{2N}. Each state circle C has an edge vector v_C. It is a cycle, because C enters and leaves each vertex by darts of that vertex.

**Step 1: gamma(t) + gamma(t*) <= N for a smoothing t and its opposite t*.**
D is connected with N vertices and 2N edges, so dim Z_1 = N + 1. It is cellular on T, so Z_1 -> H_1(T;F_2) = F_2^2 is onto and dim im(d_2) = N - 1.
Suppose a subset Q of the circles of t and t* has sum of v_C equal to 0. Every edge lies on exactly one circle of t and one of t*, so the two circles through any edge are both in Q or both outside Q. At a vertex with cyclically ordered darts h0,h1,h2,h3, one smoothing pairs h0h1 and h2h3, and the other pairs h1h2 and h3h0. Hence all four edges at the vertex have the same membership, and by connectedness Q is empty or everything. So the vectors v_C satisfy at most one linear relation. The contractible circles of t and t* have their vectors in im(d_2), so their number is at most (N - 1) + 1 = N.

**Step 2: changing one smoothing raises gamma by at most 1.**
The change splits one circle, merges two, or replaces one by one. Only a split could create two new contractible circles C1, C2; then v_C = v_C1 + v_C2 shows that the old circle C was contractible too, so the gain is 1.

**Step 3.** Going from the all-A state s_A to a state s changes B(s) smoothings, so
A(s) - B(s) + 2 gamma(s) <= N - 2B(s) + 2 gamma(s_A) + 2B(s) = N + 2 gamma(s_A).
Symmetrically A(s) - B(s) - 2 gamma(s) >= -N - 2 gamma(s_B). The states s_A and s_B are opposite, so
span <= 2N + 2(gamma(s_A) + gamma(s_B)) <= 4N.

## Computation
`python3 check_dual_states.py b 40` takes 40 random cellular torus maps without loops for each N = 2,...,8 and tests all smoothings. The maximum of gamma(t) + gamma(t*) - N was 0 for every N, while |t| + |t*| - N reached 2. This is a sanity check, not part of the proof.

## What was not done
No Lean formalization was made, because the statement is already in the literature. The published journal versions were not opened; the arXiv texts were. Zenodo, Semantic Scholar and the Palomar registry could not be reached.
