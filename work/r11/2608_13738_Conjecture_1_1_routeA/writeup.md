# d((A+A)/2) <= d(A)/2 for compact plane sets (route A)

**Source.** M. Meyer, *Norm rigidity and equality cases for the Dyn-Farkhi inequality*, arXiv:2608.13738, Conjecture 1.1.

**Statement.** Let d(S) = d_H(S, conv S) = sup_{x in conv S} inf_{s in S} |x-s| (Euclidean). For every nonconvex compact A in R^2, d((A+A)/2) <= d(A)/2.

**Verdict.** True, so the search for a counterexample could not succeed. **This folder is a duplicate**: route B of this project has the same proof, and its Lean file was accepted earlier (`own_arXiv_2608_13738_Conjecture_1_1_a9fbaecc`, id as reported in its write-up). The proof here was found, and the first full Lean draft written, before the files of routes B and C were read. `solution.lean` here was accepted as `own_arXiv_2608_13738_Conjecture_1_1_ef4eb02d` (axioms propext, Classical.choice, Quot.sound).

## Proof

Let D = d(A), x in conv((A+A)/2) = conv A, w = 2x. By compactness every point of conv A is within D of a point of A. Suppose |a+b-w| > D for all a, b in A. Then w - v is not in conv A for any v in A (otherwise some a in A has |a-(w-v)| <= D). (*)

Call v = (v1,v2,v3) in A^3 with weights c in [0,1]^3 *admissible* if sum c_i = 2 and sum c_i v_i = w.

1. *Admissible triples exist.* By Caratheodory x = sum l_i v_i with three points. Put c_i = 2 l_i. If some 2 l_i > 1, then w - v_i = (2 l_i - 1) v_i + sum_{j != i} 2 l_j v_j is in conv A, against (*).
2. *Potential.* Let z = v1+v2+v3-w and f(v) = |v1|^2+|v2|^2+|v3|^2-|z|^2. The admissible set is compact; take a minimizer of f. Here z = sum (1-c_i) v_i is in conv A, so some t in A has |t-z| <= D. Also |v_i - z| > D for each i, because v_i - z is minus (the sum of the other two vertices, minus w).
3. *Exchange.* v1, v2, v3, t have an affine dependency l != 0, sum l_i = 0, sum l_i v_i = 0 (v4 = t), with l_4 >= 0. Move the weights (c1,c2,c3,0) along l inside [0,1]^4 until a coordinate with l_i != 0 reaches 1 (l_i > 0) or 0 (l_i < 0, so i != 4). If c_i = 1, then w - v_i is a convex combination of the other three points, against (*). If c_i = 0 with i <= 3, replacing v_i = u by t gives an admissible triple.
4. *Descent.* The new z is z + t - u, so f changes by |t-z|^2 - |u-z|^2 - |t-u|^2 < 0, since |t-z| <= D < |u-z|. This contradicts minimality. QED

Nonconvexity only excludes the empty set. Two points give equality. (f = -2(v1.v2+v2.v3+v3.v1) when x = 0, so this is the functional of routes B and C.)

## Numerical check

`check.py 1 200`: 313 hill-climbing runs over sets of 3 to 8 points (Gaussian, flat, nearly collinear, perturbed lattice) gave a largest ratio d(A+A)/d(A) of 1.0000000002; the excess over 1 is attributed to floating-point error, consistent with the proof. The descent itself was run on 31300 sampled points, with every step asserted; it needed at most 3 exchanges.

## Prior art

No earlier proof was found by web search, the local tracker copy, or the GitHub queries that were answered. Several GitHub queries were refused by the rate limit. Zenodo, Palomar and Semantic Scholar were not reachable, so not searched.

## References

1. M. Meyer, arXiv:2608.13738.
2. P. van Hintum, arXiv:2606.10815.
