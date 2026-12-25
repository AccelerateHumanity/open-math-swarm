# arXiv:2501.07332 (J. F. Alm, "Monk algebras and representability"), Problem 3

## Statement
"Are there any representations of E_n({2,3}) for n > 4 that are not finite field representations? In particular, are
there any representations over a number of points not equal to a prime or prime power?"

E_n({2,3}) is the finite integral symmetric relation algebra with n atoms (1' and m = n-1 diversity atoms) whose forbidden
diversity cycles are exactly the 1-cycles aaa. A representation on N points is the same as a colouring of the edges of K_N
with exactly m colours such that:
- (F) no triangle is monochromatic;
- (W) for every edge xy of colour c and all colours a, b not both equal to c, some z has xz of colour a and zy of colour b.

"Representation over N points" means a square representation (the unit is U x U). If the unit could be any equivalence
relation, two disjoint copies of a field representation would answer the question trivially.

## Verdict: YES to both questions
**Theorem.** E_5({2,3}) (4 colours) has a representation on 40 = 2^3 * 5 points.
It is not over a finite field, since no field has 40 elements.

## Proof
**Deletion lemma.** Suppose a colouring of K_N satisfies (F) and (W), and each instance of (W) has at least two witnesses z.
Then deleting any one point leaves a colouring of K_{N-1} with (F) and (W).
*Proof.* (F) passes to subsets. For a remaining edge xy, deleting one point destroys at most one of its two or more witnesses
for (a,b). Every colour is still used: an edge xy that remains has a neighbour of every colour, by (W) with the colour
paired with another one. ∎

**The colouring.** Take F_41 and let X_0 = {1,4,10,16,18,23,25,31,37,40} be the nonzero fourth powers, with cosets
X_0, ..., X_3. Colour xy by the coset of x - y. This is well defined because -1 is in X_0. It is Comer's known 4-colour
representation.
Multiplying by nonzero elements reduces the witness counts to the edge difference 1: for (i,j) != (0,0), count the z in X_i
with 1 - z in X_j. The minimum count is 2, and the count for (0,0) is 0. `mincyc.cpp` computes this. The Lean proof checks
all 41 differences directly. By the lemma, F_41 minus {0} carries a 4-colour representation on 40 points. ∎

`verify.py` also tests (F) and (W) on the 40 points directly from the definition.

## More examples (computed, not in Lean)
The lemma applies to every Comer colouring over F_p with minimum witness count at least 2, and gives p - 1 points. The search
over primes p <= m^4 + 5 for m <= 24 (`mincyc.cpp`) finds such p for m = 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21,
22, 23, 24. For instance:

| colours | p | min witnesses | points after one deletion |
|---|---|---|---|
| 4 | 41 | 2 | 40 |
| 5 | 71 | 2 | 70 |
| 5 | 101 | 3 | 100 |
| 6 | 157 | 2 | 156 |
| 6 | 277 | 6 | 276 |
| 7 | 491 | 8 | 490 |

None of these p - 1 is a prime power. With larger counts one can delete repeatedly. `verify.py` found 5-colour representations
of every size 93 to 101 and 6-colour representations of every size 205 to 277. These ranges come from a random greedy
deletion and are not claimed to be optimal.
For 3 colours the trick fails: at p = 13 the minimum count is 1.

## What this does not show
The 40-point example is a sub-colouring of a field representation. It answers the question as printed, but it is not a new
algebraic construction. I looked for more symmetric examples on composite orders and found none:
- `groups.py` (SAT): no 4-colour translation-invariant representation exists over any abelian group of order 10 to 61 except
  Z_41, with (Z_2)^5 undecided (time limit). So the 40-point example is not invariant under a regular abelian group.
  These UNSAT answers rest on the solver and carry no separate proof certificates.
- `multipliers.py` (SAT): no example for 5, 6, 7 colours over Z_N, N not a prime power, 3 not dividing N, in the ranges
  60-200, 100-330, 180-500, with colour classes invariant under a group <-1,u> of units having at most 40, 40, 45 orbits.
  There were 14, 11 and 33 time-outs, and cases with more orbits were skipped, so this search is incomplete.
- If 3 | N there is no such example over Z_N: d = N/3 satisfies d + d = -d, which is a monochromatic triangle.

Whether there is a representation on a non-prime-power number of points that does not embed in a field one is left open here.

## Prior art
I found no published answer. Gretton, Kowalski, Pennifold and Christopher (arXiv:2609.26851) give new colourings on primes
only. Their last section says that SAT solvers, started from their colourings, find "smaller clique colourings that correspond
to Ramsey colourings". It gives no sizes or examples and does not mention this problem, but the authors may well have had
examples of this kind. Their public repository contains only the 8-colour notebook.
Not checked: the full journal version (Algebra Universalis 2026, doi 10.1007/s00012-026-00927-w; only a search extract seen),
Kowalski 2015, Zenodo, the Palomar registry, Semantic Scholar (blocked), and part of GitHub search (rate limited).

## Lean
`solution.lean` passed the checker (id `own_arXiv_2501_07332_Problem_3_second_part_08c66b60`; axioms propext, Classical.choice,
Quot.sound). `Statement` says: for some n > 4 there are a finite type U and a map h from the sets of atoms of E_n({2,3}) to the
binary relations on U that is injective, preserves union, complement in U x U, identity, converse and relative product, and
|U| is not a prime power. The proof uses n = 5 and U = Z_41 minus {0}.

## References
- J. F. Alm, Monk algebras and representability, arXiv:2501.07332.
- S. D. Comer, Color schemes forbidding monochrome triangles, 1983 (cited through Alm).
- C. Gretton, T. Kowalski, R. Pennifold, C. Christopher, arXiv:2609.26851.
