# Counterexample to the second concluding conjecture of arXiv:2405.13773

**Source.** A. M. Bernardelli, E. Vercesi, S. Gualandi, M. Mastrolilli, L. M. Gambardella,
*Lower bounds for the integrality gap of the bi-directed cut formulation of the Steiner Tree Problem*,
arXiv:2405.13773 (v4). Section 6 (Conclusion), second conjecture; also Section 4.2.2 (before Lemma 11) and Appendix A.2.

## Statement (as in the paper)

Let n > t >= 2, V = {1..n}, T = {1..t}, root r = 1, A = the arcs of the complete digraph on V.
P_CM(n,t) (eq. (15)) is the set of x in [0,1]^A with

* (15b) x(δ⁻(W)) >= 1 for all W ⊆ V \ {r} with W ∩ T ≠ ∅,
* (15c) x(δ⁻(r)) = 0,
* (15d) x(δ⁻(v)) <= 1 for all v ∈ V \ {r},
* (15e) 2 x(δ⁻(v)) <= x(δ⁺(v)) for all v ∈ V \ T.

A vertex x is *spanning* (Definition 3) if x(δ⁻(i)) + x(δ⁺(i)) > 0 for every i.

**Conjecture.** Every spanning vertex x of P_CM(n,t) with x_ij ∈ {0, 1/m} (m >= 2) has in-degree 1
(exactly one entering arc in the support) at every Steiner node. "Hence our PHI is exhaustive for every
pure half-integer spanning vertex."

The scout's brief matches the paper.

## Verdict: false (disproved). The disproof is checked in Lean.

Labels below: nodes 0..n-1, root 0, terminals 0..t-1, Steiner nodes t..n-1, and x = 1/2 on each listed arc.

### Main counterexample (n = 6, t = 5, m = 2)

Support: 0→1, 0→5, 1→4, 2→3, 3→5, 4→2, 5→1, 5→2, 5→3, 5→4. The only Steiner node, 5, has in-degree 2
(arcs 0→5 and 3→5) and out-degree 4.

*Feasibility.* Every value is in {0, 1/2}. No arc enters 0. Every node v ≠ 0 has exactly two entering arcs, so
x(δ⁻(v)) = 1. For node 5, 2·1 <= 4·(1/2) = 2. Every one of the 30 sets W ⊆ {1..5} meeting {1..4} is entered by
at least 2 support arcs; this was checked by exhaustive enumeration. Every node lies on a support arc.

*Vertex.* Let x = a·y + b·z with y, z ∈ P_CM, a, b > 0 and a + b = 1. Every inequality that is tight at x is then tight
at y. Hence y vanishes off the support. Write p = y(0→5). The tight cut constraints for W = {1}, {2}, {3}, {4},
{3,5}, {2,3,5}, {2,3,4,5}, {1,...,5} and the tight constraint x(δ⁻(5)) = 1 give

y01 + y51 = y42 + y52 = y23 + y53 = y14 + y54 = 1,
y05 + y23 = y05 + y42 = y05 + y14 = y01 + y05 = y05 + y35 = 1.

Hence y01 = y42 = y23 = y14 = y35 = 1 - p and y51 = y52 = y53 = y54 = p. The tight Steiner constraint
y51 + y52 + y53 + y54 = 2(y05 + y35) becomes 4p = 2, so p = 1/2 and y = x. The same holds for z, so x is an extreme point.

The conjecture's hypotheses all hold, but Steiner node 5 has in-degree 2. QED.

### Stronger examples (numerical search, verified exactly by `verify.py`)

The n=6 example contains the 2-cycle 3→5, 5→3, so it is not of the kind covered by Lemma 10. The conjecture as stated does not exclude
2-cycles. The following examples rule out the natural repairs:

* **n=7, t=5, no 2-cycle:** 01 51 02 52 03 53 04 54 05 65. Steiner node 5 has in-degree 2 and Steiner node 6 has in-degree 0.
  Exhaustive enumeration of labelled {0,1/2} spanning vertices of P_CM(7,5) (`enum.cpp`) finds 4356 vertices.
  Of these, 2004 violate the conjecture, and 388 of those have no 2-cycle.
* **n=9, t=5 (the scout's example (b)):** an exact rational certificate shows it is optimal over P_CM and P_BCR for a metric
  cost with all costs in {1, 3/2, 2}. However, it is **not** a vertex of P_BCR: the tight cut constraints have rank 12 < 13.
* **n=10, t=6:** support 6→1 7→1 7→2 8→2 7→3 9→3 6→4 8→4 0→5 9→5 5→6 9→7 9→8 0→9 6→9. Steiner node 9 has in-degree 2.
  This point has no 2-cycle. It is a vertex of P_BCR: its 15 tight cut constraints alone have full rank 15. It is a vertex of P_CM.
  An exact dual certificate (printed by `verify.py`) shows it is optimal for a metric cost with values in {1, 3/2, 2}.
  It therefore satisfies all the hypotheses of Lemmas 10 and 11 except in-degree 1. Its support has 15 arcs, not the
  n + t - 2 = 14 of Lemma 11(1). So the PHI heuristic (Algorithm 2), which only generates digraphs with
  n + t - 2 arcs and Steiner in-degree 1, misses it.
  A floating-point gap computation (`gap.py`: cutting planes over Steiner trees by Dreyfus–Wagner) puts its maximum
  integrality gap at about 1.0588 = 18/17. This value is numerical only and not certified.

Exhaustive search over labelled {0,1/m} spanning vertices finds no counterexample for n <= 5 (all t, m) or for n = 6 with
m >= 3. For n = 6, the conjecture fails only at (t, m) = (5, 2), with 48 labelled vertices, all containing 2-cycles. For n = 7, m = 2,
the violators occur at t = 5 (2004) and t = 6 (4680, all with 2-cycles). The search over n = 7 used only m = 2.
This matches the paper's exhaustive enumeration, which stops at n <= 5.

## Lean

`solution.lean` defines `Arc n` (ordered pairs of distinct nodes of `Fin n`), `inArcs`, `outArcs`, `PCM n t`
((15a)–(15e), with node i of Fin n being paper node i+1), and `IsSpanning`. It uses Mathlib's `Set.extremePoints`
for "vertex". `Statement` quantifies over all n, t, m with 2 <= t < n and 2 <= m. `theorem solution : ¬ Statement`
gives the n=6 counterexample. Finite facts are proved by `decide`; extremality is proved by the argument above.
The checker accepted it: PASS, id `own_arXiv_2405_13773_Second_concluding_conj_65e0bb16`, using only the standard axioms.

## Files

`solution.lean` (accepted), `verify.py` (exact checks of all four examples; it uses `metric.py` to find a cost and then
re-verifies it in rationals), `enum.cpp` (exhaustive enumeration, ranks mod a prime), `anneal.cpp` (search for
P_BCR-vertex counterexamples), `gap.py` (numerical gap).

## What remains uncertain

Nothing about the disproof. The gap value 18/17 for the n=10 example is a floating-point computation.
Prior-art search: there is no tracker entry, and web searches found nothing on this conjecture. GitHub search was rate-limited.
Zenodo, Semantic Scholar and Palomar were blocked from this machine and were not searched.
