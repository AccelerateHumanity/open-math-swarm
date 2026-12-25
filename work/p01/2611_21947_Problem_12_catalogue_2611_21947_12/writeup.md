# The bound n + 2 for the Banach-Mazur distance to the simplex is not sharp, in any dimension

**Source.** M. Lassak, S. J. Szarek, *Banach-Mazur distance and related methods of comparing convex
bodies*, arXiv:2611.21947, Problem 12: "Improve this estimate [d(C,T) <= 13/3 for n = 3, Novotny] or show
that it is optimal. More generally, improve the estimate (24) for bodies C in C^n for general n."
Estimate (24) is d(C,T) <= n + 2 for every convex body C in R^n, n >= 2, T the simplex (Lassak).

**Verdict: partial.** Proved: for every n >= 2 there is a constant c_n < n + 2 with d(C,T) <= c_n for all C.
* No value of c_n is given (the proof uses compactness), so this is a qualitative improvement of (24).
* The first part of Problem 12 (the constant 13/3 for n = 3) is **not** addressed.
* For n = 2 and n = 3 better explicit constants (9/4 and 13/3) were known; the result is of interest for n >= 4.

Statement and proof are formalised in `solution.lean` (checker: PASS, id
`own_arXiv_2611_21947_Problem_12_general_n_803da4ca`, axioms propext, Classical.choice, Quot.sound).

**Definition.** d(C,D) = inf{ l : D ⊂ a(C) ⊂ h_l(D) }, a an affine bijection, h_l a homothety of ratio l > 0.

## Proof

Put N = n + 1 and lift x in R^n to x' = (1,x) in R^N. For p = (p_0,...,p_n) let det p be the determinant of the
lifted points. If det p ≠ 0, let L_i(x) = det(p with p_i replaced by x) / det p. These are the barycentric
coordinates (Cramer): sum_i L_i(x) = 1 and sum_i L_i(x) p_i = x.

**1. Reduction.** If all p_i lie in C and L_i >= -m_i on C, with r = 1 + sum m_i > 0, then T = conv(p) satisfies
T ⊂ C ⊂ t + rT, t = -sum m_i p_i, since x = t + r · sum_i ((L_i(x) + m_i)/r) p_i. So d(C,T) <= max(r,1).
If |det p| is maximal over C, then |L_i| <= 1 on C, and this is the known bound n + 2.

**2. Main lemma.** *Let V ⊂ R^N be compact, h_0 a linear functional with h_0 > 0 on V, and suppose V spans R^N.
Let M be the maximum of |det| on V^N. Then there are v in V^N with |det v| = M and an index j such
that L_j(y) ≠ -1 for all y in V.* (Here L_j(y) = det(v with v_j replaced by y)/det v.)

Call w in V^N *maximal* if |det w| = M. By induction on k = 0,...,n we find a maximal v, a set I of k
indices and a linear functional h with

  (*) h(v_i) = 0 for i in I, and h(w_j) > 0 whenever w is maximal, w_i = v_i for all i in I, and j is not in I.

*k = 0:* h = h_0. *Step from k to k+1 <= n:* let F = span(v_i : i in I) and
U = { w_j : w maximal, w = v on I, j not in I }. U is compact and nonempty, h > 0 on U, h = 0 on F.
In R^N/F consider the compact set { u/h(u) : u in U } and an extreme point u/h(u) of its convex hull K
(Krein-Milman, and extreme points of the hull of a compact set belong to the set). Say u = w_j with w as above.
Let I' = I ∪ {j}, F' = F + Ru, and U' = { z_l : z maximal, z = w on I', l not in I' } ⊂ U.
An element y of U' is not in F', because z is a basis containing the basis w_i (i in I') of F'. So the class of
y/h(y) lies in K minus {u/h(u)}, which is convex because u/h(u) is extreme. Therefore the convex set
{ x : h(x) > 0, class of x/h(x) in K minus {u/h(u)} } contains conv U'. It does not meet F': an element of F' with
h > 0 has the class of c·u, c > 0, and gives u/h(u). So the compact convex set conv U' is disjoint from the subspace
F' and there is a linear functional h' vanishing on F' and positive on U'. This is (*) for w, I', h'.

*End:* take k = n = N - 1, and let j be the index not in I. Suppose y in V has L_j(y) = -1. Then
w = (v with v_j replaced by y) is maximal and agrees with v on I, so h(y) > 0 by (*). But y = sum_i L_i(y) v_i and
h(v_i) = 0 for i ≠ j give h(y) = -h(v_j) < 0 (apply (*) to v itself). Contradiction. ∎

(For graphs, this is the fact that an acyclic digraph has a spanning tree meeting some directed cut in one edge.)

**3. Strict inequality for one body.** Apply the lemma to V = { x' : x in C }, h_0 = first coordinate. We get points
p_i in C with |L_i| <= 1 on C and L_j > -1 on C for one j. By compactness L_j >= -1 + A on C with A in (0,2].
So d(C,T) <= n + 2 - A. (Convexity of C is only used for conv(p) ⊂ C.)

**4. Uniform constant.** Fix a simplex with vertices s_0,...,s_n and put R = sum |s_i|. For any body C take a simplex
of maximal volume in C and map its vertices to the s_i. The image of C contains all s_i, and lies in the ball of
radius R because |L_i| <= 1. The set of convex compact subsets of that ball containing all s_i is compact in the
Hausdorff metric. Let C be such a set, and p, j, A as in step 3. The functions (q,x) -> L_i^q(x)
are continuous near {p} x C, so for some radius eta > 0 every D at Hausdorff distance < eta from C contains points
q_i near p_i with det q ≠ 0, L_i^q > -1 - e on D for all i, and L_j^q > -1 + A - e on D, where e = A/(2(n+1)).
By step 1, D is at distance at most n + 2 - A/2 from the simplex. Finitely many such neighbourhoods cover, and the
largest of the finitely many constants (or n + 1, if larger) is c_n < n + 2. ∎

## What remains open

* An explicit c_n. Replacing "maximal" by "almost maximal" in step 2 loses more in the other n coordinates than it
  gains in the j-th one, so the argument does not directly give a number.
* The constant 13/3 for n = 3, and the true order of n + 2 - c_n.

## Prior art

Lookup with `cloud/prior.py` (GitHub issues, pull requests and repositories; local list of recent arXiv papers):
nothing on this question. Web searches: no improvement of n + 2 for general n found. Text search in
arXiv:2607.27041, 2603.18268 and 2607.03815 for the constants: nothing relevant.
Not opened: the papers of Lassak (1992, 2011), Guo and Novotny (known through the survey and search extracts only);
Zenodo, Semantic Scholar, the Palomar registry (blocked).

## References

1. M. Lassak, S. J. Szarek, arXiv:2611.21947 (Section 4 read).
2. M. Lassak, On the Banach-Mazur distance between convex bodies, J. Geom. 44 (1992) (not opened).
3. M. Lassak, Approximation of convex bodies by inscribed simplices of maximum volume, Beitr. Algebra Geom. 52 (2011) (extract only).
4. P. Novotny, Approximation of convex bodies by simplices, Geom. Dedicata 50 (1994) (not opened).
