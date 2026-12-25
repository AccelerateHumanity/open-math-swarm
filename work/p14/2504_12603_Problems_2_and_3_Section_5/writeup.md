# A Mazurkiewicz set that is a union of two Hamel functions in every direction

**Source.** Cheng-Han Pan, *Mazurkiewicz sets and containment of Sierpiński-Zygmund functions under rotations*, arXiv:2504.12603v2 (Fund. Math. 271, 2025), Section 5.

- Problem 2: "Is there a Mazurkiewicz set containing the graph of a Hamel function in every direction?"
- Problem 3: "Is there a Mazurkiewicz set that is a union of two Hamel functions in every direction?"

**Verdict.** Yes to both, in ZFC, with one and the same set.

**Definitions.** A Mazurkiewicz set meets every straight line of R² in exactly two points. A Hamel function (in the sense of Plotka) is h: R → R whose graph is a basis of R² over Q. "In every direction" means: for every rotation of the set about the origin.

**Known before.** Theorem 5 and Remark 4 of the paper give a Mazurkiewicz set that is a union of two Hamel functions in the vertical and horizontal directions.

## Theorem

(A) If B is a Q-basis of R² and M = B ∪ (-B) is a Mazurkiewicz set, then every rotation of M about the origin is the union of the graphs of two (disjoint) Hamel functions.

(B) (ZFC) Such a B exists.

## Proof of (A)

A rotation is Q-linear and bijective, commutes with x ↦ -x and maps lines to lines. So a rotation of M has the same form, and it is enough to treat M itself and the vertical direction.

For v ∈ R let f(v) < g(v) be the second coordinates of the two points of M with first coordinate v. Then M is the union of the graphs of f and g. Since M = -M, the points of M over -v are the negatives of those over v, so f(-v) = -g(v) and g(-v) = -f(v). Hence graph(g) = -graph(f): for each x ∈ M exactly one of x, -x lies on the graph of f, and the other lies on the graph of g.

Independence of B gives 0 ∉ B and b, -b not both in B. So M is the disjoint union of the pairs {b, -b}, b ∈ B, and each of the two graphs contains exactly one element of every pair. Each graph therefore has the form {ε_b b : b ∈ B} with signs ε_b, and this is again a Q-basis of R². ∎

## Proof of (B)

Write N(B) = B ∪ (-B), D(p,q,r) = det(q-p, r-p), and x × y = det(x,y). Call B *good* if B is Q-independent and no three distinct points of N(B) are collinear. Let c be the continuum. Fewer than c countable sets do not cover R. If |B| < c then |span_Q(B)| < c.

**Lemma 1 (one point).** Let B be good, x ∉ span_Q(B), and D(s,s',x) ≠ 0 for all distinct s, s' ∈ N(B). Then B ∪ {x} is good.

*Proof.* Independence is clear. Consider three distinct collinear points of N(B) ∪ {x, -x}.
- One is ±x and the others are s, s' ∈ N(B). For x this is excluded. For -x use D(s,s',-x) = D(-s,-s',x) and -s, -s' ∈ N(B).
- They are x, -x and s ∈ N(B). Then 0, x, s are collinear, so D(s,-s,x) = 0. But s ≠ -s, since 0 ∉ N(B), and -s ∈ N(B): excluded. ∎

**Lemma 2 (lines).** Let B be good, |B| < c, ℓ a line. There is a finite F with B ∪ F good and |N(B ∪ F) ∩ ℓ| ≥ 2.

*Proof.* While ℓ contains at most one point of N(B), add a point x of ℓ = p + Rd. The conditions of Lemma 1 exclude fewer than c points: those in span_Q(B), and at most one for each pair s ≠ s' in N(B), because the line ss' is not ℓ. The new x is not in N(B). So at most two additions suffice. ∎

**Lemma 3 (spanning).** Let B be good, |B| < c, p ∈ R². There is a finite F with B ∪ F good and p ∈ span_Q(B ∪ F).

*Proof.* Let p ∉ span_Q(B) (otherwise F = ∅). Add x = (t,t²) and then y = p - x, so that p = x + y. The conditions on t are:

1. x ∉ span_Q(B ∪ {p}). This excludes fewer than c values. It gives x ∉ span_Q(B). It also gives y ∉ span_Q(B ∪ {x}): if p - x = ax + z with z ∈ span_Q(B), then (1+a)x = p - z. For a = -1 this gives p ∈ span_Q(B), and otherwise x ∈ span_Q(B ∪ {p}), both impossible.
2. D(s,s',x) ≠ 0 and D(s,s',p-x) ≠ 0 for distinct s, s' ∈ N(B). These are polynomials in t of degree ≤ 2 whose t² and t coefficients are, up to sign, the coordinates of s'-s ≠ 0.
3. For s ∈ N(B): D(s,x,p-x) = x × (p-2s) - s × p ≠ 0. Here p ≠ 2s because p ∉ span_Q(B), so the polynomial is not zero.
4. For s ∈ N(B): D(s,-x,p-x) = -(x × p) - s × p ≠ 0. Here p ≠ 0, so the polynomial is not zero.
5. D(x,-x,p-x) = -2(x × p) ≠ 0. Again p ≠ 0.

Each of 2-5 excludes finitely many t for each of fewer than c choices, so a suitable t exists. By 1 and 2, Lemma 1 applies to B and x. By 1-5, up to the order of the points, it applies to B ∪ {x} and y. ∎

**Recursion.** Enumerate all pairs (p,d) ∈ R² × R² in order type c. At each stage the set built so far is a union of fewer than c finite sets, so its size is below c. It is good, because goodness concerns finitely many points at a time. Apply Lemma 3 to p and, if d ≠ 0, Lemma 2 to the line p + Rd. Let B be the union of all stages. Then B is good, it spans R², and every line meets N(B) in at least two points and, by goodness, in at most two. So B is a Q-basis and B ∪ (-B) is a Mazurkiewicz set. ∎

By (A), M = B ∪ (-B) answers Problem 3 positively, and hence also Problem 2.

## Verification

`solution.lean` (same folder) formalizes both problems and the complete proof, without `sorry` or added axioms, and was accepted by the project's checker (id `own_arXiv_2504_12603_Problems_2_and_3_Sect_7841a9bb`). It uses Mathlib's affine subspaces with one-dimensional direction for lines, `ncard = 2`, `LinearIndependent ℚ` together with `span ℚ = ⊤` for the graph, and the explicit rotation matrix. The definitions and the recursion scheme are adapted from our solution of Problem 1.

## Remarks and uncertainty

- Theorem 5 of the paper gives a union of two disjoint bases, but nothing about other directions. Central symmetry is what makes all directions work at once: the matching of M by parallel lines commutes with x ↦ -x.
- The two functions satisfy g(v) = -f(-v) in every direction.
- Prior art: web searches found only the paper itself. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and part of the GitHub issue search was rate limited, so novelty is not certain.

## References

- C.-H. Pan, arXiv:2504.12603v2; Fund. Math. 271 (2025).
- K. Plotka, *On functions whose graph is a Hamel basis*, Proc. Amer. Math. Soc. 131 (2003), 1031-1041 (cited through Pan's paper, not read).
