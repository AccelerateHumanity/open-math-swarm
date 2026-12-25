# Definable coordinate geometries over fields: Problems 1-4 have negative answers

**Source.** J. Madarász, M. Stannett, G. Székely, *Definable coordinate geometries over fields, part 2:
applications*, arXiv:2507.10289v1, Section 4, Problems 1-4.

**Statement.** F is any ordered field, d >= 2. Conc G is the set of relations on F^d that are first-order
definable without parameters in G. The geometries are OAff = <F^d, Bw>, Eucl = <F^d, ≅, Bw>,
Rel = <F^d, λ, Bw>, Gal = <F^d, ≅_S, Bw>, Newt = <Gal, Rest>. The paper asks whether Conc OAff is a proper subset of
(1) Conc Newt ∩ Conc Rel, (2) Conc Gal ∩ Conc Rel, (3) Conc Eucl ∩ Conc Gal, (4) Conc Eucl ∩ Conc Newt.

**Verdict.** No, in all four cases, for every ordered field and every d >= 2: each intersection equals Conc OAff.
Problem 5 (Eucl and Rel) is not treated here.

**Lean.** `solution.lean`, theorem `Swarm.solution` (and the equalities, `Swarm.conc_eq`), accepted by the checker as
`own_arXiv_2507_10289_Problems_1_4_Section_56ded7ac`; axioms propext, Classical.choice, Quot.sound only. It does not assume
Theorem 2.0.1 of the paper; the part needed is proved (Step 3).

## Proof

Conc OAff is contained in every one of these sets, and Conc Gal ⊆ Conc Newt, so it suffices to treat (1) and (4).
Let R belong to Conc Newt and to Conc Rel (resp. Conc Eucl). R is respected by every automorphism of either geometry,
hence by the group H they generate.

**Step 1: elements of H.** Coordinate 0 is time; fix a spatial coordinate i. Write [p q; r s] for the linear map with this matrix
on coordinates (0,i) and the identity on the others. H contains
- all translations and T_a = [a 0; 0 1] for all a ≠ 0. They respect Bw, ≅_S (it only concerns simultaneous pairs) and Rest;
- in case (1), M = [5/4 3/4; 3/4 5/4], which respects λ since (5/4)^2 - (3/4)^2 = 1;
- in case (4), M = [3/5 -4/5; 4/5 3/5] and its transpose, which are Euclidean isometries.

**Step 2: H contains all affine transformations.**
With b = -17/25 (case 1), b = 7/18 (case 4), the product U = M M T_b M is upper triangular:

    case 1: U = [-2/5 63/50; 0 17/10]        case 4: U = [-5/6 -22/45; 0 -7/15].

Write U = [x y; 0 z], with x, y, z ≠ 0. For t with a := 1 + tz/y ≠ 0, a direct multiplication gives
[1 t; 0 1] U T_a = T_a U, so [1 t; 0 1] is in H. If 1 + tz/y = 0, then 1 + (t/2)z/y = 1/2 ≠ 0 and
[1 t; 0 1] = [1 t/2; 0 1]^2. Transposing (M^T T_b M^T M^T = U^T, and M^T is in H), let L = [x 0; y z]. For t ≠ y/x put
a = y/(y - tx) ≠ 0; then [1 0; t 1] T_a L = L T_a, so [1 0; t 1] is in H; for t = y/x use t/2 twice.

So H contains all transvections 1 + tE_{0i}, 1 + tE_{i0}. For distinct spatial i, j,
(1 - tE_{i0})(1 - E_{0j})(1 + tE_{i0})(1 + E_{0j}) = 1 + tE_{ij}. Hence all transvections are in H.
With W = [0 1; -1 0], a product of three transvections, T_{-1} W T_{-a} W = [1 0; 0 a], so H contains all
invertible diagonal matrices. Transvections and invertible diagonal matrices generate GL_d(F); with the translations,
H contains the whole affine group.

**Step 3: an affine-invariant concept of Newt is a concept of OAff.**
(This also follows from Theorem 2.0.1 of the paper, applied to OAff and <OAff, R>. Here is a direct proof.)

*(a) The basic relations of Newt are definable in OAff with parameters 0, e_0, ..., e_{d-1}.* Lines through two distinct points are definable from Bw.
A nondegenerate parallelogram a,b,c,e (e = b + c - a, with a,b,c not collinear) is defined by: ab and ce do not meet, ac and be
do not meet, and the lines ae and bc meet. The relation e - c = b - a is defined, for a ≠ b, by the existence of p, q such that
a,b,p,q and c,e,p,q are both nondegenerate parallelograms (a point p off two parallel lines exists since d >= 2 and F is infinite).
So vector addition is definable with parameter 0. Represent a scalar t by t e_0. For i ≠ 0 the relation
w = s e_0, x = t e_i, z = st e_i is defined by: w is on the line 0e_0, x and z are on the line 0e_i, and z is on the line through w
and w + (x - e_0). This gives multiplication and the transfer between axes. Coordinates of a point are definable
through its decomposition into a sum of points on the axes. Hence every relation given by polynomial equations in coordinates,
in particular ≅_S and Rest, is definable with these parameters; hence so is every concept of Newt.

*(b) Removing the parameters.* Let ψ(y, v) be a formula over Bw with R = {v : ψ(standard frame, v)}. Let Fr(y), for y = (y_0,...,y_d),
say that every point is obtained from the points of y in at most d+1 rounds of joining two distinct points by a line. This is first-order in Bw.
The standard frame satisfies it (halving: a + b is the midpoint of 2a and 2b). If Fr(y) holds, y spans F^d affinely, so
y is the image of the standard frame under some affine bijection g. Since g respects Bw, ψ(g(std), v) holds iff
ψ(std, g^{-1}v), iff g^{-1}v is in R, iff v is in R. Therefore R = {v : there is y with Fr(y) and ψ(y, v)}, which is definable in OAff without
parameters. ∎

## Prior art and uncertainty

The lookup in public trackers, GitHub issues and repositories and the local copy of recent arXiv papers, and web searches, found no earlier solution
(checked 2026-12-25). Zenodo, the Palomar registry and Semantic Scholar could not be opened, and one GitHub query was rate limited.
Part 1 of the paper (arXiv:2507.10279) was not opened; the proof does not depend on it.

In the Lean file the time coordinate has index 0, a geometry is given as its set of basic relations, and `Statement` says
that none of the four inclusions is proper.

## Correction (December 25, 2026): follows from known results

Short deduction from Theorem 5.1.2 of J. X. Madarász, M. Stannett, G. Székely, https://arxiv.org/abs/2507.10279 , and classical results on subgroups of linear groups (O. King, J. Algebra 96 (1985), 178-193, and 132 (1990), 198-204; N. A. Vavilov, 1985). We found no paper that states the answer.

Our file is a Lean-checked proof of this, not a new result in substance.

## References
- arXiv:2507.10289 (source); arXiv:2507.10279 (Part 1, cited by the source, not opened).
