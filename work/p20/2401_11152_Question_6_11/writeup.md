# Question 6.11 of arXiv:2401.11152: yes, 12 pentachora suffice

**Source.** J. Spreer, L. Tobin, *Vertex Bounds in Triangulated d-Manifolds and an Application to 4-Manifold Complexity*, arXiv:2401.11152v2, Question 6.11.

**Statement.** Is there a 4-dimensional triangulation with f_0 > f_4/2 + 4 that has fewer than 14 pentachora?
(Closed connected generalised triangulation, Definition 2.1; the smallest example in the paper is the dumpling D_2, with f_4 = 14 and f_0 = 12.)

**Verdict.** Yes. There is a 4-pseudomanifold triangulation (Definition 6.1) with f-vector (11, 25, 34, 30, 12): 11 > 12/2 + 4 = 10.
The existence statement is proved below by hand and in Lean (`solution.lean`; the theorem `pseudomanifold_example` includes the pseudomanifold condition).
In addition, an exhaustive computer search (section 4, not formalized) says that no such triangulation has fewer than 12 pentachora, so 12 is the minimum.

The brief for this work expected a negative answer, through a bound f_0 <= (3f_4+6)/4. That bound fails for the example (it would give f_0 <= 10).

## 1. The example

Write op(i,j) for the gluing of facet i (opposite vertex i) to facet j that preserves the order of the remaining four vertices.
Take pentachora C_0, C_1, C_2 (central) and B_{c,j} for c, j in {0,1,2}, each with vertices 0,...,4. Glue

* in every B = B_{c,j}: facet 0 to facet 1 by op(0,1), and facet 2 to facet 3 by op(2,3) (this is a double snapped ball);
* facet 4 of B_{c,j} to facet j of C_c by op(4,j);
* facet 4 of C_c to facet 3 of C_{c+1} (indices mod 3) by op(4,3).

Each of the 60 facets is used exactly once, and the complex is connected. So this is a closed connected triangulation with 12 pentachora.

## 2. It has exactly 11 vertices

*At most 11.* In B, op(0,1) sends 1 to 0 and fixes 2, 3, 4, and op(2,3) sends 3 to 2 and fixes 0, 1, 4. So 0~1 and 2~3 in B.
The gluing of facet 4 of B_{c,j} to C_c carries these pairs to C_c:
j=0 gives 1~2, 3~4; j=1 gives 0~2, 3~4; j=2 gives 0~1, 3~4.
So the vertices of C_c lie in at most two classes, {0,1,2} and {3,4}.
The ring gluing op(4,3) sends 0,1,2,3 to 0,1,2,4, so it identifies the class {0,1,2} of C_c with that of C_{c+1}, and {3,4} with {3,4}.
Hence all central vertices, and all vertices 0,...,3 of the balls, lie in at most two classes. The only others are the nine vertices 4 of the balls.

*At least 11.* Label the vertices 0,1,2 of each C_c by a and 3,4 by b; the vertices 0,1 of each ball by a and 2,3 by b; and vertex 4 of B_{c,j} by its own label v_{c,j}.
Every gluing respects the labels:
op(0,1) and op(2,3) do, as just listed; op(4,j) sends 0,1 to the two elements of {0,1,2} other than j, and 2,3 to 3,4; op(4,3) sends 0,1,2 to 0,1,2 and 3 to 4.
So the 11 labels are constant on classes, and there are at least 11 classes.

## 3. It is a pseudomanifold

All gluings preserve the order 0<1<2<3<4 on the vertices they involve. So any identification of a face with itself preserves the order of its vertices, and is the identity. This is the condition of Definition 6.1, for faces of every dimension.

Computed by `example.py`: f = (11, 25, 34, 30, 12), and exactly one edge is singular; its link has Euler characteristic -6. So the example is not 1-nonsingular and does not bear on Question 6.12.
The same program reproduces the paper's data for D_0 (f = (6,13,18,15,6), one singular edge with link a torus) and D_2 (f_0 = 12, one singular edge with link of genus 3).

**Remark.** A ring of m central pentachora with three balls each has 4m pentachora and 3m+2 vertices (computed for m <= 6; the argument of section 2 is the same for every m). This exceeds f_4/2+4 for m >= 3. The ratio still tends to 3/4, so this does not answer Question 6.9.

## 4. 12 is the minimum (computer search, not formalized)

*Colouring criterion.* Let k >= 1. A connected closed triangulation with n pentachora and f_0 >= k exists iff there are n pentachora with vertices coloured by exactly k colours and a connected gluing of all facets that pairs only facets with equal colour multisets.
(One way: colour by vertex classes, merging classes if there are more than k. The other way: a pairing of facets with equal colour multisets can be realised by colour-preserving bijections, and then colours are constant on vertex classes.)

*Search* (`maxv.cpp`). A partial triangulation is built from one pentachoron, all 7 colour patterns being tried. The state is the multiset of colour multisets of the unglued facets, together with the number c of colours used and the number r of pentachora still to be added.
At each step one unglued facet F is chosen by a fixed rule. In a connected closed triangulation containing the part built so far, F is glued either to another unglued facet of the part with the same colours, or to a new pentachoron with vertices coloured as F plus one further colour, old or new. All these options are tried, so the search is exhaustive, and the part built is always connected.
Pruning:
- each new pentachoron brings at most one new colour, so c + r >= k is needed;
- each new pentachoron changes the parity of at most five colour multisets, so at most 5r of them may occur an odd number of times;
- states that have already failed are not repeated.

Result (`search.log`), the exact maximum of f_0 for f_4 = n:

| n | 2 | 4 | 6 | 8 | 10 | 12 | 14 |
|---|---|---|---|---|---|---|---|
| max f_0 | 5 | 6 | 7 | 8 | 9 | 11 | 12 |
| n/2+4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |

Since f_4 is even, the bound f_0 <= f_4/2+4 holds for every closed connected triangulation with at most 10 pentachora and fails first at 12.

*Independent checks.* `brute2.py` runs over all gluings for n = 2 and gives the maximum 5. `check4.py` handles n = 4 by a different method (parity of facet colours, then all matchings) and gives 6. The values for n = 6 to 14 rest on `maxv.cpp` alone. The value 11 at n = 12 is attained by the example above, and 12 at n = 14 by D_2.

## 5. What is certain, and what is not

* The answer "yes" is proved by hand (sections 1-3) and accepted by the Lean checker.
* The minimality of 12 depends on the search program.
* Prior art: no earlier answer was found with the lookup tool (GitHub and public trackers) and three web searches. Two pull requests of the repository open-math-agents that name the paper (133676, 292731) were opened: they state Conjecture 5.1, not this question. PR 292637 could not be opened. Zenodo, the Palomar registry and the citation index could not be searched, and one GitHub query hit a rate limit.

## References

* J. Spreer, L. Tobin, arXiv:2401.11152v2: Definition 2.1, Theorem 5.21, Corollary 5.22, Definition 6.1, Lemma 6.5, Theorem 6.4, Question 6.11.
