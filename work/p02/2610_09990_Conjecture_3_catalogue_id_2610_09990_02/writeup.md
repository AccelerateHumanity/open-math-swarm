# Equality in Winter's flag/Mahler inequality: partial results on Conjecture 3 of arXiv:2610.09990

**Source.** M. Winter, *A relation between Mahler volume and flag number for convex polytopes*, arXiv:2610.09990v1, Conjecture 3.

**Statement.** F(P) = number of complete flags of a full-dimensional polytope P in R^d.
(1) vol(P) vol((P-P)°) <= F(P)/(d!)^2; (2) for P = -P, vol(P) vol(P°) <= 2^d F(P)/(d!)^2.
Conjecture 3: (i) equality in (2) exactly for Hanner polytopes; (ii) equality in (1) exactly for Hanner polytopes and their faces.
For P = -P, (1) and (2) are the same inequality.

**Verdict: partial.** The conjecture is not settled here. What is shown:

* **Theorem A.** Equality in (1) holds iff P satisfies
  **(E)** every affine function on a face F of P extends to an affine function on P with the same range (same max and min).
* **Theorem B ("if" direction of (i) and (ii)).** Hanner polytopes and their faces attain equality.
* **Theorem C.** (E) implies that P is 2-level: for each facet, all vertices off it lie in one parallel hyperplane.
* **Theorem D.** If (ii) holds in dimension d-1, then (i) holds in dimension d. (Uses published theorems of Hanner and Hansen-Lima.)
* **Computation.** Given A and C, a finite search confirms (ii) for d <= 5; hence (i) for d <= 6 by D. This is a floating-point computer enumeration, not a hand or formal proof.
* **Open remainder.** By induction and D, the whole conjecture is equivalent to: *a non-centrally-symmetric polytope with (E), all of whose proper faces are faces of Hanner polytopes, is a Cartesian product or a join of lower-dimensional polytopes.*

Notation: "range in [a,b]" refers to values on the polytope. For a facet B, l_B is the affine function with l_B = 0 on B and max_P l_B = 1. A join X*Y is conv(X u Y) with X, Y in skew affine subspaces.

## Theorem A

Keep the notation of the paper: Q = (P-P)° = {t : max_P t - min_P t <= 1}, Q_v, D_v, and Delta = {x >= 0, sum x_i <= 1}.
The paper sums Lemma 4 over the flags, so equality in (1) holds iff Lemma 4 is an equality for every flag F. By (4) there, this says that the closed set U_F = union_v D_v Q_v, contained in Delta, has full volume, i.e. **U_F = Delta for every flag F**. For t in Q_v, v(F_k) minimises t on F_k, so (D_v t)_k = min_{F_{k-1}} t - min_{F_k} t.

*Equality implies (E).* Let f be affine on a face F_j. Non-constant f with pairwise distinct vertex values are dense, and extensions with the same range persist under limits (they form bounded sets), so assume f is of this kind (constants are trivial). Let u be its maximal vertex. Choose faces downwards from F_j: if F_k contains u and dim F_k >= 1, its minimal vertex w is not u, so some facet F_{k-1} of F_k contains u and not w. We get a flag F_0 = {u}, ..., F_j with a_k := min_{F_k} f strictly decreasing. Complete the flag up to F_d = P and put a_{j+i} := a_j - i e with e > 0. After scaling assume a_0 - a_d = 1. Since U_F = Delta, there are t in Q and a constant c with h = t + c satisfying min_{F_k} h = a_k for all k. As max h - min h <= 1, max_P h <= a_0. Moreover h = f on F_j, by induction on k: if h = f on F_{k-1}, then h - f = c' m on F_k where m >= 0 vanishes exactly on F_{k-1}. Both functions have minimum a_k < a_{k-1} on F_k, attained only off F_{k-1}; c' > 0 would give min h > min f, and c' < 0 the reverse. So c' = 0. Thus h extends f with range in [a_j - (d-j)e, a_0]. Let e -> 0.

*(E) implies equality.* Fix a flag and a point x in the interior of Delta; let a_0 = 0 and a_k = a_{k-1} - x_k, so a_0 - a_d < 1. Build h on F_0, F_1, ...: given h on F_{k-1} with range [a_{k-1}, a_0], extend it by (E) for the polytope F_k (see the next remark) with the same range, and subtract c m with c >= 0 chosen so that the minimum becomes a_k. The maximum stays a_0, attained at F_0. The resulting h on P has max - min < 1, so its linear part t is in Q, hence in some Q_v, and D_v t = x. So U_F contains the interior of Delta. QED

*Remark.* (E) passes to faces F' of P: extend from a face of F' to P, then restrict to F'.
Equivalently (E) says (P-P) n lin(F) = F-F for every face F, where lin(F) = span(F-F).

## Theorem B

For Hanner polytopes vol(H) vol(H°) = 4^d/d!. Also F(H) = 2^d d!, because F(X x Y) = binom(a+b, a) F(X) F(Y) for dim X = a, dim Y = b, and F is invariant under polarity. So (2), hence (1), is an equality. By Theorem A, H has (E); by the remark so do its faces; by Theorem A again they attain equality in (1). QED

A centrally symmetric (cs) face of a Hanner polytope is itself Hanner, so (ii) in dimension d implies (i) in dimension d. Indeed, proper faces of X x Y are products of faces, and proper faces of X (+) Y (free sum) are proper faces of X or Y or joins of proper faces of X and Y. A product is cs iff its factors are. A join X*Y of nonempty polytopes is cs only if it is a segment: if dim X >= 1 let X' be a facet of X; the facet X'*Y would have a disjoint opposite facet, but every facet of X*Y contains X or Y, so it meets X'*Y. Induct.

## Theorem C: (E) implies 2-level

Induction on d; d = 1 is trivial. All proper faces of P satisfy (E), so they are 2-level. Let d >= 2.

**C1 (adjacent facets).** *If B, G are facets and R = B n G is a ridge, then l_B is in {0,1} on the vertices of G.*
G is 2-level, so the function r on G with r = 0 on R and max 1 takes values 0, 1 on vertices, and l_B|G = c r with 0 < c <= 1. Extend r to h on P with range in [0,1]. Then h - l_B/c vanishes on G, so h = l_B/c + m l_G. On B \ G we get m l_G = h >= 0, so m >= 0. Hence l_B/c <= h <= 1, so c >= 1. Thus c = 1. QED

**C2 (codimension 3).** *A face E of codimension 3 lies in at most 4 facets.*
Let G_1, ..., G_n be the facets containing E in cyclic order, with ridges R_i = G_i n G_{i+1} (indices mod n). Project along lin(E) to R^3 with E -> 0. Since R_i is 2-level with facet E, all its vertices off E have the same image p_i. The p_0, ..., p_{n-1} span, in cyclic order, the extreme rays of a pointed 3-dimensional cone, and G_i corresponds to the 2-face spanned by p_{i-1}, p_i. The functions l_{G_i} descend to linear functions with values in [0,1] on all p_j, and by C1 l_{G_i} = 1 at p_{i+1} and at p_{i-2}. Suppose n >= 5. In the basis p_0, p_1, p_2 write points as (x, y, z). Then l_{G_2} = x. So p_3 = (1, b, c). The function l_{G_3} vanishes at p_2 = (0,0,1) and p_3 and is 1 at p_1, so l_{G_3} = y - b x. Its value at p_0 is -b <= 1, so b >= -1. Now p_4 = (x_4, y_4, z_4) has x_4 = l_{G_2}(p_4) in [0,1] and l_{G_3}(p_4) = 1, so y_4 = 1 + b x_4 >= 0. But p_4 is none of p_0, p_1, p_2 and so lies strictly on the other side of the plane spanned by p_0, p_2 from p_1, i.e. y_4 < 0. Contradiction. QED

In particular, if E lies in exactly the facets H, G, G_3, G_4 (cyclic order) and y is a vertex of (G_3 n G_4) \ E, then y is in neither G nor H, and l_G(y) = l_H(y) = 1 by C1 (G_3 is adjacent to G, and G_4 to H).

**C3 (facets meeting B).** Fix a facet B. Call a facet G *good* if l_B is in {0,1} on all its vertices, else *bad*. B is good. *Every facet G with G n B nonempty is good.*
Induct on the codimension k of K = G n B in P. For k = 1, G = B, and k = 2 is C1. Let k >= 3 and suppose some facet G with G n B of codimension k is bad; put K = G n B. The facets containing K are connected through ridges containing K, so on a path from B to G there is a good facet H followed by an adjacent bad facet. That bad facet contains K, and by induction its intersection with B has codimension >= k, so it equals K. Rename it G. Let R = H n G, a ridge containing K, with R n B = K.

Vertices of G off K have l_B > 0. Those of R off K have l_B = 1, since H is good. So the vertices of G violating goodness are off R, and s := min of l_B over the vertices of G \ R satisfies 0 < s < 1. By C1, l_H = 1 at the vertices of G \ R and l_G = 1 at the vertices of H \ R.

*(a) All vertices of H \ R are in B.* On G, the function l_B - s l_H is 0 on K, 1 at the vertices of R \ K, and in [0,1) at those of G \ R. By (E) there is m with l_B - s l_H + m l_G in [0,1] on P. If a vertex of H \ R had l_B = 1, then 1 + m <= 1, so m <= 0; at a vertex z of B \ H the value is then -s l_H(z) + m l_G(z) < 0, a contradiction. As H is good, (a) follows.

*(b) There is no vertex y with l_B(y) = l_G(y) = l_H(y) = 1.* By (a), l_B + l_G takes on H the values 0 on K, 1 at the vertices of R \ K, and 1 at those of H \ R. By (E) there is n with l_B + l_G + n l_H in [0,1] on P. At a vertex of G \ R with l_B = s this gives n >= -s > -1; at y it gives n <= -1. Contradiction.

*(c) Let E be a facet of R containing K (it exists as k >= 3). The facet X != R of G with E in X also has the form G n G' with G' a good facet.* Let E' != R be the other facet of H containing E, and G_4 the other facet of P containing E'. Vertices of E' \ E are in H \ R, hence in B by (a), and not in K. So G_4 n B strictly contains K and G_4 is good by induction (or is B). If E lies in 3 facets, then X = G n G_4. Otherwise, by C2, the facets are H, G, G_3, G_4 in cyclic order and X = G n G_3. Take a vertex y of (G_3 n G_4) \ E. As G_4 is good, l_B(y) is 0 or 1. By (b) and the remark after C2 it is not 1. So y is in B \ K, G_3 n B strictly contains K, and G_3 is good.

Now (a)-(c) apply to any good facet adjacent to G through a ridge containing K. The facets of G containing K are connected through faces E as in (c) (codimension of K in G is >= 2). So every facet X of G containing K lies in a good facet, and l_B = 1 at every vertex of X \ K. Let u be a vertex of G \ K. Modulo lin(K), u - K is a combination sum c_i (x_i - K) with c_i >= 0, where the x_i are vertices of G such that K and x_i span a face of dimension dim K + 1; each x_i lies in some facet of G containing K, so l_B(x_i) = 1. Choose a facet X of G containing K and not u, and let r be the normalised facet function of X on the 2-level polytope G. Then 1 = r(u) = sum c_i r(x_i) <= sum c_i. As l_B vanishes on K, l_B(u) = sum c_i >= 1, so l_B(u) = 1. So G is good, a contradiction. QED

**C4.** Suppose a vertex u has 0 < l_B(u) < 1, and take one with the least such value. u does not minimise l_B, so it has a neighbour v with l_B(v) < l_B(u); by the choice of u, v is in B. A facet containing the edge uv (d >= 2) meets B, so it is good by C3, contradicting l_B(u). QED

**A consequence used to see where symmetry enters.** Let P be 2-level and let u, w be vertices such that the smallest face containing both is P. No facet contains both, and none misses both, since then the proper face opposite to it would contain both. So with origin (u+w)/2 the facet inequalities become f_G <= 1 with f_G in {-1, 1} at u, w and at every vertex, so |f_G| <= 1 on P for all G, i.e. P = -P. Thus in a polytope with (E) any two vertices are antipodal vertices of a cs face (the smallest face containing both).

## Theorem D: the centrally symmetric case

Assume (ii) in dimension d-1. Let K = -K have dimension d and equality in (2), so K has (E). By Theorem A and the assumption its facets are faces of Hanner polytopes.

**D1.** Faces G of Hanner polytopes satisfy
**(S')** *if g: G -> [0,1] is affine, X = {g=1}, Y = {g=0} and A is a face of G with A n X empty, then some affine h: G -> [0,1] is 1 on X and 0 on Y u A.*
(X, Y, A may be empty.) First, Hanner polytopes H satisfy (S): for disjoint proper faces A, X there is an affine h: H -> [0,1] with h = 1 on X, 0 on A. Segments: clear. Products: A = A_1 x A_2 and X = X_1 x X_2 are disjoint in some factor (both are then proper there); use that factor. Free sums: A = A_1*A_2, X = X_1*X_2 with proper, possibly empty faces, disjoint in each factor. In each factor take a linear f_i with |f_i| <= 1, equal to 1 on X_i and -1 on A_i: from (S) if both are nonempty (a function with range [-1,1] attaining both values on a cs body is linear), a supporting functional if one is empty, 0 if both are. Then |(f_1, f_2)| <= 1 on the free sum.

(S') for Hanner H: if X is empty take h = 0; if A is empty take h = g; if g is constant, then A n X empty forces one of these cases or X empty. If Y is empty use (S). If X and Y are nonempty then g - 1/2 is linear, so Y = -X; for h from (S) applied to X, A with A nonempty, evaluating at -x and -a gives h(centre) >= 1/2 and <= 1/2, so h = 0 on -X = Y.
Points: clear. Products G_1 x G_2: g = g_1 + g_2. If X is empty take h = 0, and if A is empty take h = g. Otherwise A and X = X_1 x X_2 are disjoint in a factor, say A_1 n X_1 is empty, where X_i is the face of G_i on which g_i is maximal. Then g_1 is not constant on G_1 (A_1 is nonempty). Let Y_1 be the face where g_1 is minimal, so Y is contained in Y_1 x G_2; apply (S') in G_1 to the rescaled g_1 with X_1, Y_1, A_1. Joins G_1*G_2: affine functions on a join are arbitrary pairs of affine functions; apply (S') to g|G_i, X n G_i, Y n G_i, A n G_i in each G_i. Every proper face of a Hanner polytope is built from Hanner polytopes and points by products and joins, so D1 follows. QED

**D2.** *K = conv(G u -G) for each facet G* (Theorem C, since the vertices off G lie on the parallel supporting hyperplane, which contains -G).

**D3.** *Disjoint proper faces A, B of K lie in {f = -1} and {f = 1} for a linear f with |f| <= 1 on K.* Let G be a facet containing A, B_1 = B n G, and C = (-B) n G. By D2, B = conv(B_1 u -C). Let phi be linear with |phi| <= 1 on K and B = {phi = 1} n K. On G, {phi = 1} = B_1 and {phi = -1} = C. Since A n B_1 is empty, (S'), rescaled to [-1,1], gives h: G -> [-1,1] with h = 1 on B_1 and -1 on C u A. Extend h to a linear f on R^d. By D2, |f| <= 1 on K. Also f = -1 on A, f = 1 on B_1, and f = 1 on -C. QED

By Hanner's theorem [Hanner 1956; quoted in Lima 1978] a normed space whose unit ball has the property that disjoint faces lie in disjoint parallel hyperplanes has the 3.2 intersection property, and by Hansen-Lima [1981] the unit balls of finite-dimensional real spaces with that property are exactly the Hanner polytopes. So K is Hanner. QED

## Computation (`classify.py`, output `classify5.log`)

Let P have (E), let B be a facet and T = {l_B = 1}. By C, P = conv(B u T). Shear so that one vertex of T is 0 in lin(B). By C1 every vertex difference z of T satisfies phi_R(z) in {-1,0,1} for the linear parts phi_R of all normalised facet functions of B, and z is in B-B by (E). So, given B, T is a clique containing 0 in an explicit finite set. The script runs through all facets B from the list of dimension d-1 and all such cliques T, keeps the 2-level polytopes, requires all facets to be in the list for d-1 and equality in (1), and compares isomorphism types of vertex-facet incidence (which determine a 2-level polytope up to affine maps) with the list of faces of Hanner polytopes.

| d | types with equality | Hanner polytopes and faces | largest ratio among the other 2-level candidates |
|---|---|---|---|
| 2 | 2 | 2 | none |
| 3 | 5 | 5 | none |
| 4 | 13 | 13 | 0.98214 |
| 5 | 34 | 34 | 0.99524 |

The lists coincide in each case. For d = 5, 621,869 candidate sets T were tested. Hull computations are in floating point (Qhull, tolerance 1e-6) with values then rounded to integers; this is strong evidence but not a certified proof. The canonical form was tested on random relabellings of all types up to d = 5.

Run: `pip install numpy scipy igraph; python3 classify.py 5` (about 14 minutes; dimension 4 takes seconds).

Spot check of Theorems A and C (`python3 check_E.py .`): for 383 random full-dimensional 0/1 polytopes in dimension 3 and 291 in dimension 4, (E) on facets (tested by linear programming) held exactly when the ratio was 1, and every such polytope was 2-level. 13 of the 4-dimensional samples were 2-level without (E), so the converse of Theorem C is false.

## What remains uncertain

* The non-symmetric classification for d >= 6 (the open remainder above), hence (i) for d >= 7.
* Theorem D relies on the theorems of Hanner and Hansen-Lima. The original papers could not be opened here; their statements were taken from search extracts (the abstract of Lima 1978 and an encyclopedia entry on Hanner polytopes).
* No Lean formalisation was made.
* Prior art: no later work on the equality case was found by web search. Zenodo, the Palomar registry and Semantic Scholar were not reachable, and several GitHub searches were rate-limited.

## References

* M. Winter, arXiv:2610.09990.
* O. Hanner, *Intersections of translates of convex bodies*, Math. Scand. 4 (1956), 65-87.
* A. B. Hansen, A. Lima, *The structure of finite dimensional Banach spaces with the 3.2. intersection property*, Acta Math. 146 (1981), 1-23.
* A. Lima, *Intersection properties of balls in spaces of compact operators*, Ann. Inst. Fourier 28 (1978), 35-65.
