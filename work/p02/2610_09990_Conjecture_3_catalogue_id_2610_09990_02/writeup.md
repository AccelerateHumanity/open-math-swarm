# The equality cases in Winter's flag/Mahler inequality: a proof of Conjecture 3 of arXiv:2610.09990

**Source.** M. Winter, *A relation between Mahler volume and flag number for convex polytopes*, arXiv:2610.09990v1, Conjecture 3.

**Statement.** F(P) = number of complete flags of a full-dimensional polytope P in R^d.
(1) vol(P) vol((P-P)°) <= F(P)/(d!)^2; (2) for P = -P, vol(P) vol(P°) <= 2^d F(P)/(d!)^2.
Conjecture 3: (i) equality in (2) is attained exactly for the Hanner polytopes; (ii) equality in (1) is attained exactly for the Hanner polytopes and their faces.
For P = -P, (1) and (2) are the same inequality. As usual "is a Hanner polytope / a face of one" is meant up to invertible linear (in (i)) and affine (in (ii)) maps, and d >= 1.

**Verdict: claimed proof of both parts** (hand proof, only a small part formalised in Lean, not yet refereed).

**Structure.**
* Theorem A: equality in (1) holds iff **(E)** every affine function on a face F of P extends to an affine function on P with the same range.
* Theorem B: Hanner polytopes and their faces attain equality.
* Theorem C: (E) implies that P is 2-level.
* Theorem D: (E) implies that P is a face of a Hanner polytope, and a Hanner polytope if P = -P.

A and D give (ii); A, D and B give (i). An earlier version of these notes had A-C and D only under an induction hypothesis with two cited theorems; the present proof of D is complete and does not use them.

Notation: "range in [a,b]" refers to values on the polytope. For a facet B, l_B is the affine function with l_B = 0 on B and max_P l_B = 1. A join X*Y is conv(X u Y) with X, Y in skew affine subspaces. "cs" = centrally symmetric (about some point). <S> is the smallest face containing S. The facets of a point: the empty set, with facet function 1.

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

## Theorem D: preliminaries

Let HH be the class of all faces (nonempty) of Hanner polytopes, up to affine maps.

**Facts on HH.**
* **(H1)** HH contains the points and is closed under products and joins. Every member of dimension >= 1 is a join of two nonempty members, or a product of two members of positive dimension, or a free sum of two Hanner polytopes of positive dimension. A cs member is a Hanner polytope. (From the description of faces after Theorem B. For joins: X, Y may be taken to be proper faces of Hanner polytopes H, H', replacing H by H x segment if X = H; then X*Y is a face of H (+) H'.)
* Call a polytope *irreducible* if it is not a join of two nonempty polytopes. A segment is reducible. **(H2)** *Products of two polytopes of positive dimension, and cs polytopes of dimension >= 2, are irreducible.* For cs ones see after Theorem B. In a product, vertices (x,y), (x',y') with x != x', y != y' are not adjacent, and the graph of these non-adjacencies is connected unless both factors are segments; in a join of Z and W every vertex of Z is adjacent to every vertex of W. A square is cs. So an irreducible member of HH of dimension >= 1 has dimension >= 2 and is a product or a free sum of Hanner polytopes.
* **(H3)** *If H in HH has a facet R which is a product (of positive-dimensional polytopes), then H is a pyramid over R or a product.* If H = Z*W, then R = Z'*W, say, and Z' is empty by (H2), so Z is a point. If H is a free sum of Hanner polytopes, its facets are joins of two nonempty polytopes, contradicting (H2).
* **(H4)** Decompositions of a polytope into product-indecomposable factors, and into irreducible join components, are unique. (P is a product, resp. a join, iff the linear matroid of the linear parts of its facet functions, resp. of the facet functions themselves as elements of the space of affine functions, is disconnected; take the connected components.) Faces of a join X*Y are the A*B with A, B faces (possibly empty). So an irreducible face of a join lies in one irreducible component.
* **(S)** *If A, C are disjoint nonempty faces of L in HH, there is an affine h: L -> [0,1] with h = 1 on A and h = 0 on C.* Induction. Products: A = A_1 x A_2 and C = C_1 x C_2 are disjoint in one factor; use that factor. Joins: choose h on each factor separately, by induction if A_i and C_i are both nonempty, and constant otherwise. Free sums X_1 (+) X_2 of Hanner polytopes centred at 0: A = A_1*A_2 and C = C_1*C_2 with proper faces, disjoint in each factor. Take linear f_i on X_i with |f_i| <= 1, f_i = 1 on A_i, f_i = -1 on C_i: from (S) if both are nonempty (a function on a cs body with range [-1,1] attaining both ends is linear), a supporting functional if one is empty, 0 if both are. Then |(f_1, f_2)| <= 1 on the free sum; rescale. Segments: clear.

**Theorem D.** *A polytope P with (E) is in HH. If P is cs, it is a Hanner polytope.*

The second sentence follows from the first by (H1). Induction on d = dim P. For d <= 1 it is trivial. For d = 2, P is a 2-level polygon (Theorem C), i.e. a triangle or a parallelogram. Let d >= 3. All proper faces of P have (E), so they are in HH.

**Facts on P** (d >= 3, (E)).
* **(F1)** P and its faces are 2-level. If G, B are facets with G n B a ridge, then l_B restricted to G is the facet function of G n B in G. A point of a 2-level polytope Q at which all facet functions of Q are 0 or 1 is a vertex. (Let Z be the face with the point p in its relative interior. If dim Z > 0, some facet function r of Q cuts out a facet of Z. Then r(p) > 0, so r(p) = 1 = max, so r = 1 on Z, a contradiction.)
* **(F2)** For vertices u != w, <u,w> is cs with u, w antipodal ("a consequence" after Theorem C). So for a vertex t of <u,w>, u + w - t is a vertex of P.
* **(F3)** *Let E be a face of codimension 3. It lies in 3 or 4 facets. If there are 4, with ridges R_0, ..., R_3 in cyclic order and vertices q_i in R_i \ E, then q_0 + q_2 - q_1 - q_3 is in lin(E).* In the notation of C2 with n = 4, p_3 = (x,y,z) in the basis p_0, p_1, p_2. The functions l_{G_1} = z and l_{G_2} = x are 1 at p_3 by C1. And l_{G_3} = y - b x with b = y(p_3), and it is 1 at p_0, so b = -1. Hence p_3 = p_0 - p_1 + p_2.
* **(F4)** *No quads at a product or cs facet.* (a) *If B = B_1 x B_2 is a facet and E = B_1' x B_2' with facets B_i' of B_i, then E lies in exactly 3 facets of P.* (b) *If B is a cs facet, every codimension-2 face E of B lies in exactly 3 facets of P.* Otherwise there is a facet H containing E and not adjacent to B at E. Let R, R' be the two facets of B containing E. By C1 l_H is 1 at the vertices of R \ E and R' \ E, so l_H = r_R + r_{R'} on B, where r_R, r_{R'} are the facet functions in B. In (a) this is 2 at the vertices off both R and R'. In (b) it is 2 at the antipodes of vertices of E (E is nonempty as d >= 3). Contradiction.
 In both cases, if G, G' are the facets other than B through R and R', then G n G' is a ridge containing E and not contained in B.

## Step 1: a product facet

**Proposition 1.** *If P has a facet B which is a product, then P is a product or a pyramid over B.* In both cases P is in HH: the factors and the base are faces of P.

Let B = B_1 x ... x B_k, k >= 2, with product-indecomposable B_i, and let A_i be the affine span of B_i. Write points of P as (a_1, ..., a_k, s) with s = l_B; this is unique up to a shear a_i -> a_i + s t_i. Let T be the face {s = 1} and T_i its projection to A_i (faces are often identified with vertex sets). For a facet B_i' of B_i with facet function r on A_i, let R = B_i' x prod_{j != i} B_j ("a ridge of type i") and G_R the facet of P with G_R n B = R. Then l_{G_R} = r(a_i) + c_R s. We call T n G_R the top of G_R. It is nonempty.

**1a.** *If T_i contains a translate B_i + t, then T_i = B_i + t.* For each r we have 0 <= r + c_R <= 1 on T_i and r has range 1 on B_i + t, so T_i lies in the same strips as B_i + t.

**1b.** *If T_i = B_i + t for some i, then P is a product with factor B_i.* Shear to t = 0. Write C = B_i and D for the product of the other B_j. For facet functions r of C, r + c_R maps T_i = C into [0,1], so c_R = 0. So for a vertex z of T, r(z_i) = l_{G_R}(z) is 0 or 1 for all r, and z_i is a vertex of C by (F1). All vertices b of C occur. As P projects onto C, S_b := {a_i = b} is a face of P, S_b = Q_b x {b}, where Q_b contains D x {s=0} as a facet; and P is the convex hull of the S_b. Let [b,b'] be an edge of C and psi a facet function of Q_b. If psi is s or 1-s, then psi >= 0 on Q_{b'}. Otherwise psi takes both values 0 and 1 on D x 0 (Q_b is 2-level; a facet of Q_b disjoint from D x 0 has psi = 1 on D x 0, so psi = 1 - s). Extend psi from S_b to h on P with range in [0,1]. On the face over [b,b'] we have h = psi + m v, where v is the coordinate with v(b) = 0, v(b') = 1. On D x {b'} the range of h is [m, 1+m], so m = 0. So psi >= 0 on Q_{b'}. Hence Q_{b'} is contained in Q_b, by symmetry they are equal, and by connectedness of the graph of C all Q_b agree. So P = Q_b x C.

**From now on assume that P is not a product.** We show that T is a point (then P is a pyramid).

**1c.** *Suppose R, a ridge of type i, is itself a product. Then G_R is a pyramid or a product by (H3).* Write G_R = H_1 x H_2 x ... x H_n with indecomposable factors, where R = H_1' x H_2 x ... x H_n (n = 1 is allowed). Every B_j with j != i is, by (H4), one of H_2, ..., H_n or a factor of H_1'. In the first case T_j contains a translate of B_j and 1a, 1b give a contradiction. So all B_j, j != i, are factors of H_1'. If H_1' has at least two factors, then H_1 is a pyramid over H_1' by (H3), since it is indecomposable. So one of the following holds:
 * **(Pt)** H_1 is a pyramid over H_1'. The top of G_R is a point in the coordinates of the factors of H_1' (in particular in all A_j, j != i) and a translate of H_l for l >= 2; these H_l are factors of B_i'.
 * **(F)** k = 2 and H_1' = B_j. Then the projection of the top of G_R to A_i is a translate of B_i'.

**1d.** *Let R, R' be ridges of types i != i', both products and both (Pt). Then G_R and G_{R'} are pyramids with the same apex.* Let E = R n R', of codimension 3. By (F4), S = G_R n G_{R'} is a ridge of P with S n B = E and S not in B. Its top lies in both tops. Coordinates j != i are constant on the top of G_R and coordinate i is constant on the top of G_{R'}, so the top of S is a single point z. In G_R = H_1 x ... x H_n, E arises from R by replacing the factor B_{i'} of H_1' by a facet, so S = H_1^ x H_2 x ... x H_n with a facet H_1^ of H_1. Its top contains full translates of H_2, ..., H_n, so n = 1, and G_R is a pyramid with apex z. The same holds for G_{R'}.

**1e.** *If all G_R are pyramids over R with the same apex z, then T = {z}.* If p is in T, then r(p_i) + c_R >= 0 = r(z_i) + c_R for all R, so p - z is in the recession cone of B, which is 0.

**k >= 3.** Every R is a product and (F) does not occur, so all are (Pt). By 1d any two ridges of different types have the same apex, hence all ridges do. Use 1e.

**k = 2, dim B_1, dim B_2 >= 2.** All ridges R are products. Let R be of type 1 and (Pt), and R' of type 2 and (F). Then G_{R'} = N x B_2' with facet B_1 of N, and with S, E as in 1d, S = N' x B_2'. So the projection of the top of S to A_2 contains a translate of B_2', which is not a point; but the top of G_R is constant in A_2, a contradiction. So if some type 1 ridge is (Pt), all type 2 ridges are (Pt), and then all type 1 ridges are; 1d and 1e finish. The same holds with the types exchanged. Otherwise all type 1 ridges are (F): the projection of the top of G_R to A_1 is B_1' + v_R for every facet B_1' of B_1. Let B_1', B_1'' be adjacent facets of B_1, E' = B_1' n B_1'' (nonempty), with R, R'', r, r'', c, c''. As r'' takes the values 0 and 1 on B_1' and r'' + c'' is in [0,1] on T_1, we have r'' + c'' = 0 on E' + v_R. So the points of the top of G_R above E' + v_R lie in G_{R''}, and E' + v_R is contained in (B_1'' + v_{R''}) n {r + c = 0}. By the same reasoning with R, R'' exchanged the latter is E' + v_{R''}. So v_R = v_{R''}. The facets of B_1 are connected through ridges, so v_R = v is constant, and T_1 contains B_1 + v. By 1a, 1b P is a product, a contradiction.

**k = 2, B_2 = [0,1] (a segment), with coordinate y.** Let G_0, G_1 be the facets of P other than B through B_1 x {0}, B_1 x {1}. Then l_{G_0} + l_{G_1} = 1 + (c_0 + c_1) s, which is a constant m in {0,1,2} on the vertices of T. m = 2 is impossible since G_0 contains a vertex of T. If m = 1, then T_2 is a translate of [0,1] (both G_0 and G_1 meet T), a contradiction by 1b. So m = 0: *T is contained in G_0 n G_1, and l_{G_0} + l_{G_1} = 1 - s.* Shear so that y = l_{G_0}; so y = 0 on T.
If B_1 is a segment too, the same applies to it, so T is a point. Let dim B_1 >= 2. The facet N := G_0 = conv(B_1 x {0} u T) is in HH and has the facet B_1, which is not a product. We regard y-independent functions on P as functions on N; such a function is >= 0 on P iff it is on N, since (b,y,s) -> (b,0,s) maps P to N.

**(+)** *Let b be a vertex of B_1 and z != z' vertices of T, such that (b,0), (b,1), z, z' lie in a common proper face L of P. Then there is a vertex t of T such that b + z - t and b + z' - t are vertices of B_1 (in N).* Let A_1 = <(b,1), z>, A_0 = <(b,0), z'>, both in L. If they were disjoint, (S) and (E) would give h: P -> [0,1] with h = 1 on A_1 and 0 on A_0. On B = B_1 x [0,1], h = phi(b') + m y with phi(b) = 0, m = 1, and the range of h forces phi = 0. So h - y is a multiple of s and h is constant on T, contradicting h(z) = 1, h(z') = 0. So A_1 and A_0 have a common vertex t. As A_1 is in G_1 and A_0 is in G_0, t is in G_0 n G_1, so s(t) = 1. By (F2), (b,1) + z - t and (b,0) + z' - t are vertices of P; they have s = 0. This proves (+).

By (H1) there are three cases.
* *N is a product.* Its non-product facet B_1 must be {point} x N_2 with N = [0,1] x N_2, so T_1 is a translate of B_1, a contradiction by 1b.
* *N = X*Y is a join* with B_1 = X'*Y, X' a facet of X, Y nonempty. If X' is empty, T is a point. Otherwise T = X \ X' lies in the proper face {r_{X'} = 1} of X, so in a facet X'' of X. Suppose T has two vertices z != z'. Let b be a vertex of Y. The y-independent function l_{X''*Y} of N shows that (b,0), (b,1), z, z' lie in a proper face of P. Take t from (+). In the direct sum of the linear hulls of X and Y (homogeneous coordinates), b + z - t has the components z - t (of weight 0) and b != 0. A vertex of X'*Y has one component zero, so z = t. In the same way z' = t, a contradiction.
* *N = X_1 (+) X_2 is a free sum of Hanner polytopes*, centred at 0. Then B_1 = X_1'*X_2' and T = -B_1. As dim N >= 3 we may assume dim X_1 >= 2. Choose vertices b != b_1 of X_1' and b_2 of X_2', and z = -b_1, z' = -b_2. Since b and -b_1 are not antipodal, they lie in a common facet of X_1 (F2). With a facet of X_2 containing -b_2 this gives a facet of N containing b, z, z', and hence, as before, a proper face of P containing (b,0), (b,1), z, z'. Take t = -b_t from (+), b_t a vertex of B_1. A vertex of B_1 has one of its components in X_1, X_2 equal to zero and the other in X_1' or X_2'. If b_t is in X_1', then b - b_2 + b_t has second component -b_2, which is neither 0 nor in X_2'. So b_t is in X_2', and b - b_2 + b_t has first component b != 0, so b_t = b_2. Then b - b_1 + b_2 has second component b_2 != 0, so b = b_1, a contradiction. QED

**From now on P has no product facet.**

## Step 2: an irreducible facet

**Proposition 2.** *Suppose P has no product facet, and P has an irreducible facet B. Then T := {l_B = 1} is a point (P is a pyramid), or T is not a point and P has a maximal irreducible proper face of codimension >= 2.* ("Maximal irreducible" = maximal among the irreducible proper faces of P.)

By (H2), B = C_1 (+) C_2 is a free sum of Hanner polytopes. Centre it at 0. B is not a product, so it is not a square and dim B >= 3. Let NN be the set of the linear g with {g <= 1} a facet inequality of B. It is closed under g -> -g and consists of all pairs (g_1, g_2) with g_i facet normals of C_i. For g in NN let R_g = B n {g = 1}, G_g the facet of P with G_g n B = R_g, and l_g := l_{G_g} = (1-g)/2 + c_g s. As in Step 1, l_g + l_{-g} is constant on T, equal to 0 or 1. If it is 0, T lies in G_g n G_{-g} and l_g is constant on T; we call g *fixed*. If it is 1, l_g takes both values 0 and 1 on T; we call g *full*. So g is fixed iff it is constant on T. (Here g is regarded as a function on P depending on a splitting; constancy on T does not.) Let T_g := T n G_g.

**(\*\*)** *If g, k are in NN, k != g, -g, and k is full, then k is not constant on T_g.* Since k != g, -g, l_k takes both values 0 and 1 on the vertices of R_g. Suppose l_k = e in {0,1} on T_g. Put u = 1 - 2e. On G_g the function l_k + u s takes values in {0,1} at the vertices (the value on T_g is 1 - e). Extend it to h on P with range in [0,1]. Then h = l_k + u s + v l_g for a number v. If x is a vertex of R_g with l_k(x) = 0, then h(-x) = 1 + v, so v <= 0. If l_k(x) = 1, then h(-x) = v, so v >= 0. So v = 0. As k is full, some vertex of T has l_k = 1 - e, and h = 1 - e + u = 2 - 3e there, which is 2 or -1. Contradiction.

**2a. All g fixed.** Then T is a point.

**2b. No g is fixed.** We derive a contradiction. Consider G_g in HH, with facet R_g. It is not a product. Suppose it is a join. R_g is a facet of it, so G_g = U*V, R_g = U'*V with a facet U' of U and V nonempty. By (\*\*) T_g = U \ U' is not a point, so U' is nonempty. Let V' be a facet of V and E = U'*V'. Let R_k be the other facet of B containing E; k != -g since E is nonempty. The facet U*V' of G_g contains E and differs from R_g, so by (F4b) it equals G_g n G_k. It contains T_g, so l_k = 0 on T_g, and k is fixed by (\*\*), a contradiction. So G_g is a free sum of Hanner polytopes with a centre w_g for every g, and s(w_g) = 1/2. As w_g is in G_g, l_g(w_g) = 0. For k != g, -g, l_k takes both values 0, 1 on R_g, so by symmetry of G_g and the range of l_k, l_k(w_g) = 1/2. Say dim C_1 >= 2 and choose g = (g_1, g_2), k_1 = (g_1', g_2), k_2 = (g_1', -g_2), k_3 = (g_1, -g_2) with g_1' != g_1, -g_1. As g - k_1 + k_2 - k_3 = 0, we have l_g - l_{k_1} + l_{k_2} - l_{k_3} = q s with a constant q. At w_g this reads 0 - 1/2 + 1/2 - 1/2 = q/2, so q = -1. At w_{k_1} (none of g, k_2, k_3 is k_1 or -k_1) it reads 1/2 - 0 + 1/2 - 1/2 = q/2, so q = 1. Contradiction.

**2c. Some f is fixed and T is not a point.** T lies in G_f and G_{-f}. G_f is in HH and is not a product. If G_f is a free sum of Hanner polytopes with centre w, then T = 2w - R_f and G_{-f} = conv(-R_f u T) is a prism over -R_f, a product, which is excluded. So G_f is a join. Let J_1, ..., J_n (n >= 2) be its irreducible components, with R_f = J_1'*J_2*...*J_n, J_1' a facet of J_1. Then T = J_1 \ J_1', so J_1 and J_1' are not points. J_1 is an irreducible proper face of codimension >= 2. Let X be a maximal irreducible proper face containing J_1. Suppose X is a facet. X is not a product, so it is cs by (H2). X contains T, and X n B is nonempty as it contains J_1'. By symmetry of X, X n B = 2w - T where w is the centre of X. X is the convex hull of these two parallel faces, so dim(X n B) >= d - 2; so X n B is a ridge, X = G_k for some k in NN, and k is fixed since T is in G_k. But G_k is cs, which was just excluded (applied to f := k). So X has codimension >= 2. QED

**2d.** *If P is cs, it has no irreducible facet* (still assuming no product facet, d >= 3). P is not a pyramid. T is the image of B under the central symmetry of P, and B is cs, so T is a translate of B. So every g in NN takes its maximum and minimum over T at distance 2, is not constant on T, and is full. This is case 2b, which is impossible.

## Step 3: a maximal irreducible face of codimension >= 2

**Reduction.** Let P have no product facet. If P has an irreducible facet, then by Proposition 2 P is a pyramid over a proper face (and we are done) or it has a maximal irreducible proper face X of codimension >= 2. If P has no irreducible facet, any maximal irreducible proper face X (vertices are irreducible) has codimension >= 2. So fix such an X.

If F is a proper face containing X, then X lies in an irreducible component of F, and this component equals X by maximality. So F = X*Y_F with a face Y_F, and Y_{F'} = Y_F n F' if X c F' c F. Let 𝒴 be the set of all vertices of the Y_G, G a facet containing X. The remaining vertices of P (neither in X nor in 𝒴) are called *far*. Thus w is far iff no facet contains X and w, i.e. l_G(w) = 1 for all facets G containing X.

**3a.** *For each affine function phi on X there is a unique affine function phi^ on P with phi^ = phi on X and phi^ = 0 on 𝒴.* Uniqueness: X u 𝒴 contains the vertices of two facets. Existence: for a ridge R = G n G' containing X let phi_R be the function on P that is phi on X and 0 on Y_G and Y_{G'}. It suffices that all phi_R agree. If codim X = 2 there is only one R. Let codim X >= 3. As the facets containing X are connected through ridges containing X, and the ridges containing X inside one facet are connected through codimension-3 faces containing X, it suffices that phi_R is the same for all R containing a fixed codimension-3 face E containing X, E = X*Y_E. Let q_i be as in (F3) (or q_0, q_1, q_2 if E lies in 3 facets); all q_i are in 𝒴. The function which is phi on X, 0 on Y_E and 0 at q_0, q_1, q_2 is well defined. With 3 facets it is equal to each phi_R. With 4 facets this is so if it is 0 at q_3. By (F3), z := q_0 + q_2 - q_1 - q_3 is in lin(E); write z = z_X + z_Y with z_X, z_Y in the linear hulls of X and Y_E (homogeneous coordinates; functions are extended linearly). We have to show phi(z_X) = 0. Let G be the facet containing E, q_0, q_1 and Y = Y_G. For affine phi: X -> [0,1], psi: Y -> [0,1], extend the function (phi, psi) on G = X*Y to h: P -> [0,1]. Then
 h(q_2) - h(q_3) = phi(z_X) + psi(z_Y + q_1 - q_0) lies in [-1,1].
 Let psi be the facet function of the facet Y_{R_0} of Y; it is 0 on Y_E and q_0 and 1 at q_1. So psi(z_Y + q_1 - q_0) = 1 and phi(z_X) <= 0. With the facet function of Y_{R_1} we get phi(z_X) >= 0. So phi(z_X) = 0 for all phi: X -> [0,1], hence for all affine phi.

**3b.** *If phi^(w) = 0 for all far w and all phi, then P is a join.* Let W be the set of vertices of P not in X. If sum a_x x + sum b_y y = 0 (x in X, y in W, homogeneous coordinates), applying phi^ gives phi(sum a_x x) = 0 for all phi, so sum a_x x = 0. So the affine hulls of X and W are skew and P = X*conv(W).

**3c.** *Let X' be a facet of X with facet function r, G a facet containing X, and B the other facet containing the ridge X'*Y_G. Then l_B = r^ + c l_G with c in {0,1}.* By (F1) l_B - r^ vanishes on G. At a vertex y of 𝒴 not in G (it exists as codim X >= 2) l_B(y) = c l_G(y) = c.

**3d.** *phi^(w) <= 0 for every far w and every affine phi >= 0 on X.* It suffices to take facet functions r of X (they generate the nonnegative functions; if X is a point take r = 1, X' empty). In 3c, if c = 1, then r^(w) = l_B(w) - 1 <= 0. Let c = 0, so r^ = l_B, and suppose l_B(w) = 1. Fix a vertex x_0 of X. The tangent cone of P along X is generated by lin(X) and the vectors y - x_0 with y in 𝒴 and X*y a face of dimension dim X + 1 (such faces are proper as codim X >= 2). So w - x_0 = e + sum c_i (y_i - x_0) with e in lin(X), c_i >= 0, and some c_1 > 0. Let G_1 be a facet containing X*y_1. Extend the function which is r on X and 1 on Y_{G_1} from G_1 to h: P -> [0,1]. Then D := h - r^ is 0 on X, h >= 0 on 𝒴, and 1 at y_1. So D(w) >= c_1 > 0. But D(w) = h(w) - l_B(w) <= 0. Contradiction.

**3e.** *If P is not a join, then c = 1 for some X', G in 3c.* Otherwise r^ is a facet function l_B for every facet function r of X, so r^(w) >= 0, and r^(w) = 0 by 3d for all far w. The functions r span all affine functions on X, so 3b applies.

**3f.** *If c = 1 for (X', G), there are a far vertex w, a vertex x of X \ X', and y, y' in 𝒴 with w + x = y + y' and phi^(w) = -phi(x) for all phi.*
Let Y = Y_G, let Y' be a facet of Y (empty if Y is a point), G' the other facet containing the ridge X*Y', and E = X'*Y' (codimension 3, nonempty as d >= 3). On the vertices of G', l_B = r^ + l_G is 0 on E and 1 off E. So B n G' = E is not a ridge, and E lies in 4 facets, in cyclic order G, B, H, G'. Vertices off E in the four ridges: x_1 in G' n G (x_1 in X \ X'), y_1 in G n B (y_1 in Y \ Y'), w in B n H, y_2 in H n G'. Here H n G' is the facet X'*Y_{G'} of G', so y_2 is in 𝒴. By (F3) x_1 + w - y_1 - y_2 = a + b with a, b in the linear hulls of X' and Y' (total weight 0). For affine phi: X -> [0,1], psi: Y -> [0,1], extended to h on P,
 h(w) - h(y_2) = -phi(x_1 - a) + psi(y_1 + b) lies in [-1,1].
 Put x = x_1 - a, y = y_1 + b, so w + x = y + y_2. The facet function psi of Y' in Y gives psi(y) = 1 (b is in the hull of Y'), so phi(x) >= 0 for all phi: X -> [0,1]. The facet function r of X' gives r(x) = 1, so psi(y) >= 0 for all psi: Y -> [0,1]. Taking phi, psi = 1, 0 the weight of x is at most 1, and applied to 1 - r it is at least r(x) = 1. As the total weight of w + x - y - y_2 is 0, y has weight 1 too. So x is a point of X and y is a point of Y. They are vertices by (F1): for a facet X_i of X let l be the function of the facet of P other than G through X_i*Y. It is (r_i, 0) on G, so l(w) + r_i(x) = l(y_2), and r_i(x) is an integer in [0,1]. Similarly for y with the facets through X*Y_j. Moreover r(x) = 1, so x is not in X'. Applying phi^ to w + x = y + y_2 gives phi^(w) = -phi(x). For phi = 1 this is -1, so w is neither in X nor in 𝒴. Put y' := y_2.

**Conclusion of Step 3 so far:** P is a join (done), or there are w, x, y, y' as in 3f. Assume the latter.

## Step 4: P not centrally symmetric

Suppose P is not cs (and not a join, without product facets, X as above, w, x, y, y' from 3f). We derive a contradiction.

**4a.** *Let L be a facet containing x and w. Then L contains 𝒴 and all far vertices.* Let phi = l_L restricted to X, D = phi^ - l_L. Then D = 0 on X, D = -l_L <= 0 on 𝒴, and D <= 0 at far vertices by 3d. So D <= 0 on P, and {D = 0} is a face. It contains X and w, since phi^(w) = -phi(x) = 0. As w is far, {D = 0} = P. So l_L = phi^. It is 0 on 𝒴, and at far vertices it is both <= 0 and >= 0.

Let U = <x, w>. By (F2) it is cs, and since P is not cs, U is a proper face, so facets L as in 4a exist. By 4a U contains 𝒴 and all far vertices; Z := U n X is a face of X containing x. Z != X as w is far. In particular X is not a point, so dim X >= 2. U contains x, w, y, y', and w + x = y + y', with y != x, so U is not a segment and is irreducible (H2).

**4b.** *For every facet X'' of X containing Z, with facet function r, r^ = l_B for a facet B of P. B contains U and X'', and the vertices of P not in B are those of X \ X''.* Let k be far. For each facet L containing U, (l_L|X)^ = l_L by the proof of 4a, and this vanishes at k. So with the "point" v_k in the cone over X given by phi(v_k) = -phi^(k) (3d), l_L(v_k) = 0 for all L containing U. The intersection of X with these L is Z. So v_k is in the cone over Z, and r^(k) = -r(v_k) = 0. So r^ >= 0 on P, with zeros exactly at X'', 𝒴 and the far vertices. If c = 1 in 3c for (X'', G) for some G, 3f gives a far w_1 with r^(w_1) = -1, a contradiction. So c = 0 and r^ = l_B.

We record: **(4.1)** *if k is far and r'' is the facet function of a facet X'' of X containing Z, then r''^(k) = 0.*

**4c.** *The facet B in 4b is a join.* It is not a product. Suppose it is irreducible. We use Step 2 for B, with T = X \ X''. X is irreducible of dimension >= 2, so it is not a pyramid and T is not a point. Let G be a facet containing X and f in NN with G n B = R_f = X''*Y, Y = Y_G nonempty. B = C_1 (+) C_2 and R_f = C_1'*C_2' with f = (f_1, f_2), C_i' = C_i n {f_i = 1}. T and X'' lie in parallel hyperplanes of the affine hull of X, so lin(T) is contained in lin(X''). *It suffices to find g, k in NN with k != g, -g, such that k - g is constant on X'' and g is not constant on T.* Indeed, then k - g is constant on T. So k is not constant on T, i.e. k is full. But l_g = 0 on T_g, so g and hence k is constant on T_g, contradicting (\*\*).
 *X'' is contained in C_1 or C_2, say in C_1.* As T is not a point and lin(T) is in the linear hull of C_1, some facet normal g_1 of C_1 is not constant on T. Take g = (g_1, g_2), k = (g_1, -g_2).
 *Otherwise* X'' = K_1*K_2 with nonempty faces K_i of C_i'. So X'' is a join. X is a product or cs (H2). If X = X_1 x X_2 is a product, then X'' = X_1' x X_2, say, is a join, so X_1' is a point by (H2), X_1 is a segment, and T is a translate of X''. If X is cs, then T is a translate of -X''. In both cases any g that is not constant on X'' is not constant on T. Y is nonempty and Y, X'' are complementary in R_f, so say K_1 != C_1'. As K_1 is a proper face of the facet C_1' of C_1, there is a facet normal k_1 != f_1 of C_1 with k_1 = 1 on K_1. Take g = (f_1, -f_2) and k = (k_1, -f_2). Both are 1 on K_1 and -1 on K_2. So k - g = 0 on X'', and g is not constant on X''. Also k != g and k != -g (compare on K_1).

**4d.** *Let X'' be a facet of X containing Z, and B from 4b. Then X'' has a vertex j not in Z, and X'' is a join.* U is irreducible, so it lies in one irreducible component J_1 of the join B. Let J be the join of the other components, J nonempty. The vertices of B are those of X'' and of U, so J is contained in X'' and J n Z is empty. x is in Z, hence in J_1 n X''. So X'' = J*(J_1 n X'') is a join.

**4e.** *X is cs.* If not, X = X_1 x X_2 is a product (H2) and not a square. Every facet of X containing Z is a join by 4d. Take one; after renaming the factors it is X_1' x X_2. By (H2) X_1' is a point, so X_1 is a segment, and dim X_2 >= 2 since otherwise X is a parallelogram, which is cs. Z = {pt} x Z_2 with Z_2 a face of X_2 as Z lies in {pt} x X_2. If Z_2 != X_2, let X_2' be a facet of X_2 containing Z_2. Then X_1 x X_2' is a facet of X containing Z and a product of positive-dimensional polytopes, not a join, a contradiction. If Z_2 = X_2, then Z = {pt} x X_2 is a facet of X, and 4d with X'' = Z gives a vertex of Z not in Z, a contradiction.

**4f. The final contradiction.** Let x~ be the antipode of x in X. Choose a facet X'' of X containing Z and j from 4d, and let j~ be its antipode. X'' contains no antipodal pair, so j~ is not in X'', hence not in Z, and j~ != x; also j != x as j is not in Z, and j != x~ as x~ is not in X''. So
 w + x = y + y',  x + x~ = j + j~,  j, j~ not in Z, j and j~ different from x and x~.
 As P is not cs, <w, x~> is a proper face (F2). Let L be a facet containing it. *x is not in L:* otherwise, by 4a, L contains x, w and l_L = (l_L|X)^, and l_L = 0 at x and at x~, so l_L = 0 at the centre of X, so on X, so l_L = 0, a contradiction. So l_L(x) = 1, and l_L(y) + l_L(y') = 1, l_L(j) + l_L(j~) = 1. All we know about (y,y') and about (j,j~) is symmetric, so by renaming we may assume that y and j are in L.
 Let A_1 = <w, j> and A_0 = <y, x~>, faces of L. As y is in some Y_G, and G = X*Y_G, A_0 is the edge with vertices y, x~.
 * *y is not in A_1.* Otherwise k := w + j - y is a vertex of P by (F2), and phi^(k) = phi(j) - phi(x) for all phi. For phi = 1 this is 0, so k is not in X. If k is in 𝒴, phi(j) = phi(x) for all phi, so j = x, a contradiction. If k is far, then phi(j) <= phi(x) for all phi >= 0 by 3d; with phi and 1 - phi for phi: X -> [0,1] we again get j = x.
 * *x~ is not in A_1.* Otherwise k := w + j - x~ is a vertex of P, and phi^(k) = phi(-x + j - x~) = -phi(j~). For phi = 1 this is -1, so k is far. By (4.1) r''(j~) = 0 for all facets of X containing Z, so j~ is in Z, a contradiction.
 So A_0 and A_1 are disjoint faces of L, which is in HH. By (S) and (E) there is an affine h: P -> [0,1] with h(w) = h(j) = 1 and h(y) = h(x~) = 0. From w + x = y + y' we get h(x) = h(y') - 1 <= 0. From x + x~ = j + j~ we get h(x) = 1 + h(j~) >= 1. Contradiction. QED

So a non-cs P with (E) is a product, a pyramid or a join of proper faces, and is in HH.

## Step 5: P centrally symmetric

Let P = -P have (E), d >= 3. If P has a product facet, then by Proposition 1 it is a product (a pyramid of dimension >= 2 is not cs). Its factors are cs faces, so they are Hanner polytopes by induction, and so is P.

Let P have no product facet. By 2d it has no irreducible facet. Let X be a maximal irreducible proper face; it has codimension >= 2 and 3a-3f apply. P is not a join (H2). A proper face contains no antipodal pair.

**5a.** *c = 1 in 3c for some G, for every facet X' of X.* If X is a point, this is 3e. Otherwise let x be a vertex of X'. -x is far, since a facet containing X contains x. If c = 0, then r^ = l_B with x in B, so r^(-x) = l_B(-x) = 1, contradicting 3d.

**5b.** *phi^(0) = 0 for all phi*, since r^(0) = l_B(0) - l_G(0) = 1/2 - 1/2 = 0. So the phi^ are linear functions.

**5c.** *Every vertex k of P is in X, in -X, or satisfies phi^(k) = 0 for all phi.* This is clear for k in X or 𝒴. Let k be far. For phi >= 0 we have phi^(k) <= 0, so phi^(-k) >= 0. If -k is far, then also phi^(-k) <= 0, so phi^(k) = 0 for all phi >= 0, hence for all phi. If -k is in 𝒴, phi^(k) = 0. Otherwise -k is in X.

Let V_2 be the set of vertices k with phi^(k) = 0 for all phi; V_2 = -V_2, and V_2 contains 𝒴, which is nonempty. Let K be the common kernel of the linear functions phi^. V_2 is in K. Since phi^ = phi on X, the linear span of X meets K only in 0 (if sum a_x x is in K, then phi(sum a_x x) = 0 for all affine phi on X, in homogeneous coordinates, so sum a_x x = 0). The vertices span R^d, so R^d = span(X) (direct sum) span(V_2), and
 P = C_1 (+) C_2, C_1 = conv(X u -X), C_2 = conv(V_2),
 a free sum of cs polytopes of positive dimension. Each C_i has (E): a proper face of C_i is a face of P, so an affine function on it extends to P with the same range, and we restrict to C_i. By induction C_1, C_2 are Hanner polytopes, and so is P. This completes the proof of Theorem D. QED

## Conclusion

(ii): if P is a face of a Hanner polytope, equality holds in (1) (Theorem B). If equality holds, P has (E) (Theorem A), so P is a face of a Hanner polytope (Theorem D).
(i): for P = -P (1) and (2) are the same inequality. If P is a Hanner polytope, equality holds in (2). If equality holds, P has (E) and is cs, so it is a Hanner polytope by Theorem D. QED

## Checks by computer

* `check_lemmas.py D`: builds all faces of Hanner polytopes of dimension <= D as 0/1 slack matrices and tests, on all of them, 3a (existence of phi^), 3d (sign at far vertices), (\*\*) of Step 2, and (S) on random pairs of faces. No failure for D = 6 (2, 5, 13, 34, 94 types in dimensions 2-6; output `check_lemmas6.log`). Ranks and least squares are in floating point.
  The stable set polytope of the 4-cycle, a 2-level polytope without (E), fails (S), as a control. These tests illustrate the lemmas on the polytopes that do occur; they cannot test the contradictions in Steps 1, 2 and 4.
* `classify.py` (output `classify5.log`): independent confirmation of the final statement in low dimensions. Given Theorems A and C, a finite search over all facets B and all candidate sets T finds the types with equality:

| d | types with equality | Hanner polytopes and faces | largest ratio among the other 2-level candidates |
|---|---|---|---|
| 2 | 2 | 2 | none |
| 3 | 5 | 5 | none |
| 4 | 13 | 13 | 0.98214 |
| 5 | 34 | 34 | 0.99524 |

  The lists coincide. For d = 5, 621,869 candidate sets T were tested. The hulls are computed in floating point (Qhull) with rounding, so this is evidence, not a proof. The proof above does not use it.
* `check_E.py .`: for 674 random 0/1 polytopes in dimensions 3 and 4, (E) (by linear programming) held exactly when the ratio was 1.

## What remains uncertain

* The proof is by hand and long. It was re-derived step by step by its author (an AI system) and then read once more, line by line, by a second AI agent while preparing the formalisation, without finding an error. It has not been read by a human referee. The parts most worth an independent look are Step 1 (cases of 1c, 1d), Step 2 (\*\*), and Step 4.
* No Lean proof of the conjecture: the checker has not accepted anything for it. `draft.lean` compiles without `sorry` and contains the statement and, proved:
  * Hanner polytopes, as defined there, are full-dimensional polytopes with P = -P (`isHanner_isFullPolytope`);
  * Hanner polytopes and their faces, and their affine images, have (E) (`isHannerFace_hasE`). This is a direct induction over products and free sums and does not use Theorem A or the volume and flag formulas of Theorem B;
  * for P = -P the equality in (i) is equivalent to the equality in (ii) (`equality_i_iff_equality_ii`).

  Not formalised: Theorem A (both directions), Theorem C, Theorem D, and (H1) (a cs face of a Hanner polytope is Hanner). Mathlib has no facets, ridges, polytope face lattice, flags or pulling triangulations; these have to be developed first.
* Prior art: no later work on the equality case was found by web search or on GitHub. Zenodo, the Palomar registry and Semantic Scholar were not reachable.

## References

* M. Winter, *A relation between Mahler volume and flag number for convex polytopes*, arXiv:2610.09990.
* O. Hanner, *Intersections of translates of convex bodies*, Math. Scand. 4 (1956), 65-87 (origin of Hanner polytopes; not consulted).
* A. B. Hansen, A. Lima, *The structure of finite dimensional Banach spaces with the 3.2. intersection property*, Acta Math. 146 (1981), 1-23 (related characterisation of Hanner polytopes; not consulted and not used).
