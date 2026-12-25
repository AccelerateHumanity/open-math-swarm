# The Grötzsch graph is not generically universally rigid on the line

**Source.** G. Z. Dantas e Moura, T. Jordán, C. Silverman, *On generic universal rigidity on the line*, arXiv:2305.14027, Section 2 (after Conjecture 1): they recall the question of T. Jordán and V.-H. Nguyen (*On universally rigid frameworks on the line*, Contrib. Discrete Math. 10 (2015) 10-21) "whether the triangle-free Grötzsch graph is generically universally rigid in R^1", and write "We leave the latter question open."

**Statement.** G has vertices w, u_0..u_4, v_0..v_4 and the 20 edges v_i v_{i+1}, u_i v_{i-1}, u_i v_{i+1}, u_i w (indices mod 5). p: V -> R is generic if its 11 coordinates are algebraically independent over Q. It is universally rigid if every q: V -> R^D (D >= 1) with the same edge lengths has all the same pairwise distances. Question: is every generic p universally rigid?

**Verdict: no.** There is a nonempty open set of positions p, none of which is universally rigid. Generic positions are dense, so some generic p is not universally rigid. (Other generic p may well be universally rigid; nothing is claimed about them.)

**Lean.** `solution.lean` proves `¬ Statement`. Accepted by the project checker, id `own_arXiv_2305_14027_Question_on_the_Groetz_f6893818`, axioms propext, Classical.choice, Quot.sound only.

## Proof

Base position p0 (integers; a few non-adjacent vertices coincide, which is harmless because only positions near p0 are used):

| | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| u_i | -3 | 1 | -3 | 5 | 0 |
| v_i | -5 | 3 | -5 | 3 | 0 |

and w = -1.

Let F = {w, u_2, u_4, v_3} (a 4-cycle, stretched at p0) and M = {u_0, u_1, u_3, v_0, v_1, v_2, v_4}. Each x in M has exactly one neighbour c(x) in F: c(u_0)=c(u_1)=c(u_3)=w, c(v_0)=u_4, c(v_1)=u_2, c(v_2)=c(v_4)=v_3. The 20 edges are the 4 inside F, these 7, and the 9 edges inside M

v_0v_1, u_0v_4, u_0v_1, v_1v_2, u_1v_0, u_1v_2, u_3v_2, u_3v_4, v_4v_0 (each written as an ordered pair x y).

Fix numbers a: a(u_0)=0, a(u_1)=-1, a(u_3)=4, a(v_0)=3, a(v_1)=-1, a(v_2)=-3, a(v_4)=1.

For p near p0 put

- h_x = (p_x - p_c(x))^2 - (a_x - p_c(x))^2 for x in M,
- g_xy = (h_x + h_y - (p_x - p_y)^2 + (a_x - a_y)^2)/2 for the 9 edges xy inside M.

**Realization q.** Let q fix each y in F at (p_y, 0), and send x in M to (a_x, z_x), where the vectors z_x satisfy |z_x|^2 = h_x and z_x . z_y = g_xy on the 9 edges. Then all 20 edge lengths agree with p:

- edges inside F: clear;
- x c(x): (a_x - p_c)^2 + h_x = (p_x - p_c)^2;
- xy inside M: (a_x - a_y)^2 + h_x + h_y - 2 g_xy = (p_x - p_y)^2.

**The vectors z_x.** Use 16 coordinates, one for each of the 9 edges and one for each of the 7 vertices of M. In the coordinate of an edge e = xy, z_x has entry l_e, z_y has entry g_e/l_e, and all others have 0. Here l_e = 1/10, except l_e = 2 for e = u_3v_2. In its own coordinate z_x has entry sqrt(r_x), where

r_x = h_x - (sum of l_e^2 over e with first end x) - (sum of (g_e/l_e)^2 over e with second end x).

These vectors have the required norms and inner products as soon as all r_x > 0. So q lives in R^17.

**Values at p0.** h = (3, 4, 11, 16, 32, 28, 5) in the order u_0, u_1, u_3, v_0, v_1, v_2, v_4. All g_e = 0 except g(u_3v_2) = -6. Hence

r = (149/50, 199/50, 699/100, 1599/100, 3199/100, 19, 499/100), all positive.

The r_x are polynomials in p, so they stay positive in a neighbourhood of p0.

**Not congruent.** u_0 and v_3 are not adjacent. The squared distance in q is (a(u_0) - p(v_3))^2 + h(u_0), which is 9 + 3 = 12 at p0, while in p it is 36. By continuity they differ near p0.

So every p in some neighbourhood of p0 has an equivalent non-congruent realization in R^17.

**Generic points are dense.** Take 11 algebraically independent reals t_x (R has infinite transcendence degree over Q). For a rational c != 0 the numbers p0_x + c t_x are again algebraically independent, since the substitution X_x -> p0_x + c X_x is an automorphism of Q[X]. For c small they lie in the neighbourhood. QED

**Consistency with known results.** Every injective realization of G on the line has a stretched cycle (Fisher, Fraughnaugh, Langley, West 1997). Here it is w u_2 v_3 u_4 (positions -1, -3, 3, 0; the edge u_2v_3 of length 6 = 2 + 3 + 1), and q indeed keeps it on the line. The 16-vertex augmented graph of the source is universally rigid because of its added vertices; the argument above does not apply to it.

## Files

- `verify.py`: checks the table, the 20 edges, r_x > 0 and 12 != 36 in exact rational arithmetic.
- `search.py`, `opt.py`, `intsearch.cpp`: how the certificate was found (enumerate the possible fixed sets F, semidefinite feasibility, then an annealing search over small integers).
- `gen.py`: writes `solution.lean` from the certificate.

## Prior art and what was not checked

Web searches found no later answer. The later paper O. Gabsdil, E. Hirschi, J. Portier, *On sparse universally rigid graphs in R*, arXiv:2610.41581, treats large girth and edge counts; a text search in it finds no mention of the Grötzsch graph. A GitHub issue search for the arXiv number returned nothing, but most other GitHub searches hit rate limits. Zenodo, the Palomar registry, Semantic Scholar and citation lists could not be opened. The Jordán-Nguyen paper was not opened; its question is taken from arXiv:2305.14027.

## References

- arXiv:2305.14027 (source); T. Jordán, V.-H. Nguyen, Contrib. Discrete Math. 10 (2015) 10-21.
- D. C. Fisher, K. Fraughnaugh, L. Langley, D. B. West, The number of dependent arcs in an acyclic orientation, J. Combin. Theory Ser. B 71 (1997) 73-78.
- arXiv:2610.41581.
