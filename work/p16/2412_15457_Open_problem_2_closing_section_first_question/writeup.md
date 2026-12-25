# Properly out-coloured spanning arborescences in a union of n-1 spanning arborescences

**Source.** K. Bérczi, T. Király, Y. Yamaguchi, Y. Yokoi, *Rainbow Arborescence Conjecture*, arXiv:2412.15457v2, Section 6 (Conclusion), open problem 2, first question.

**Verdict.** The answer to the first question is yes (complete proof below, formalized in `solution.lean`). The second, stronger question of the same item (incoming and outgoing arcs all of distinct colours) is *not* settled here, nor is the Rainbow Arborescence Conjecture.

## Statement

An arborescence is a rooted tree with all arcs directed away from the root. Let A_1,...,A_{n-1} be spanning arborescences on the same n vertices; the arcs of A_i have colour i and parallel arcs of different colours are kept. A set of arcs is *properly out-coloured* if any two of its arcs with the same tail have different colours.

**Theorem.** The union of A_1,...,A_{n-1} contains a properly out-coloured spanning arborescence.

It is convenient to prove: *if S is a nonempty finite vertex set and K is a set of at least |S|-1 colours, each colour c in K being given by a spanning arborescence A_c on S, then the union contains a properly out-coloured spanning arborescence on S.*

## Proof

Induction on |S|; the case |S| = 1 is trivial. Let F be a properly out-coloured arborescence contained in the union, with vertex set T in S and root r, and with |T| maximum. If T = S we are done, so let R = S \ T be nonempty. Let U be the set of colours of K not used by F.

1. **|U| >= |R|.** F has |T|-1 arcs, so |U| >= (|S|-1) - (|T|-1) = |R|.

2. **For c in U no arc of A_c goes from T to R.** Otherwise it could be added to F: its head is new, and c is not used in F, so F would stay a properly out-coloured arborescence, on a larger vertex set.

3. **For c in U, A_c restricted to R is a spanning arborescence of R.** The root of A_c is in R, as otherwise by (2) everything reachable from it would lie in T. By (2) the A_c-parent of a non-root vertex of R lies in R, so the whole path from the root of A_c to a vertex of R stays in R.

4. **Induction.** Choose i in U (possible by (1)). The set U \ {i} has at least |R|-1 colours, so by (3) and induction there is a properly out-coloured spanning arborescence F' of R, with root r', using only colours of U \ {i}.

5. **Gluing.** The path in A_i from the root of A_i (in R, by (3)) to r (in T) enters T and by (2) never leaves it again. Let y -> x_1 be the arc by which it enters T, and let x_1 -> x_2 -> ... -> x_m = r be the rest of the path, all in T. Define F'' as the union of
   - F';
   - the arcs of F whose head is not among x_1,...,x_m;
   - the arcs y -> x_1 -> x_2 -> ... -> x_m = r of colour i.

6. **F'' is a spanning arborescence of S with root r'.** Every vertex other than r' has exactly one entering arc and r' has none (vertices of R: from F'; the x_j: the arcs of colour i; other vertices of T: from F, and these are not r = x_m). Every vertex is reachable from r': the vertices of R through F'; then the x_j through y; for another vertex v of T, take the path of F from r to v, and its last vertex among the x_j (r is one). From there on the path consists of arcs kept in F''.

7. **F'' is properly out-coloured.** Colour i occurs neither in F nor in F', and the arcs of colour i in F'' form a path, so have different tails. Arcs of F have tails in T and arcs of F' have tails in R; F and F' are each properly out-coloured. QED

The proof is constructive and gives a polynomial-time algorithm (inclusion-wise maximality of F, i.e. that no arc can be added, is all that is used).

**Why this does not give the stronger questions.** In step 5 colour i may be used on several consecutive arcs, so the result need be neither properly coloured in the strong sense nor rainbow.

## Checks

- `solution.lean`: statement and full proof in Lean 4 with Mathlib. There the arborescence is defined by: no arc enters the root, no two arcs enter the same vertex, all vertices are reachable from the root. The Lean theorem covers every n >= 1.
- `check.py`: runs the recursion of the proof on 60000 random instances (2 <= n <= 12; paths, stars, random trees, repeated arborescences), asserts the inequality (1) and claim (3), and verifies each output. No failure.
- The authors report (Remark 4.7) that the rainbow conjecture, hence this statement, was verified by computer for n <= 8.

## Prior work

The question is repeated as open in arXiv:2511.18263 (Remark 3.6 and closing section; the stronger form is called there the Properly Colored Arborescence Conjecture). Searches of GitHub, local tracker copies and the web on 2026-12-25 found no earlier answer. An open pull request in google-deepmind/formal-conjectures (no. 11378) states only the rainbow conjecture. Zenodo, the Palomar registry and Semantic Scholar could not be searched from this machine, and GitHub issue search answered for the phrases "rainbow arborescence" and "properly out-colored arborescence" and for the arXiv number, but was rate-limited for "properly colored (spanning) arborescence" and "out-colored arborescence".

## References

1. K. Bérczi, T. Király, Y. Yamaguchi, Y. Yokoi, Rainbow Arborescence Conjecture, arXiv:2412.15457v2.
2. Y. Bai, K. Bérczi, J. K. Siemelink, Approximating maximum properly colored forests via degree bounded independent sets, arXiv:2511.18263.
3. The Rainbow Arborescence Problem on Cycles, arXiv:2511.04953 (merged into 1).
