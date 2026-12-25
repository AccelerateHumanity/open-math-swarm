# Latin Tableau Conjecture: a partial result and a larger computation

**Status: partial. The conjecture itself remains open.** Nothing here has been checked in Lean.

## Formal statement

`LatinTableau.SimpleGraph.LatinTableauConjecture (μ : YoungDiagram) : μ.toSimpleGraph.CDSColorable`

Cells are adjacent iff distinct and in a common row or column. `CDSColorable` asks for a proper colouring by naturals
such that, for every k, the number of cells with colour < k is S_k, the maximum size of a union of k independent sets.
The case k = 0 and the empty diagram are harmless; the statement is faithful to Chow–Tiefenbruck (arXiv:2408.04086).

Write δ_k = S_k − S_{k−1} (the chromatic difference sequence, CDS). Let Δ = max(first row, first column).
Identify cells with edges of the bipartite graph B (rows versus columns); independent sets are matchings of B, and Δ is
the maximum degree. By König, a set of edges is a union of k matchings iff all its degrees are ≤ k; so δ_k = 0 for k > Δ.
δ is weakly decreasing for every bipartite B (de Werra 1971; Proposition 1 of arXiv:2408.04086).

## Theorem 1 (any finite bipartite graph B)

Suppose there is 0 ≤ a ≤ Δ with δ_1 − δ_a ≤ 1 and δ_{a+1} − δ_Δ ≤ 1 (a condition on an empty block is void).
Then the line graph of B is CDS-colourable. In particular the conjecture holds for every Young diagram whose CDS
splits into at most two runs, each with maximum minus minimum at most 1.

*Proof.* Let b = Δ − a. Colour E(B) properly with Δ colours and let F_0 be the union of a of the classes. Then every
vertex v has deg(v) − b ≤ deg_{F_0}(v) ≤ a. Among all edge sets F with these degree bounds take one of maximum size.

Claim: |F| = S_a. Clearly |F| ≤ S_a. Let M have all degrees ≤ a and |M| = S_a, and suppose |F| < |M|. At each vertex v
pair min(f, m) of the f edges of F∖M at v with as many of the m edges of M∖F at v. The pairings split the symmetric
difference into alternating closed trails (equally many edges of each kind) and alternating open trails. Since |M| > |F|, some open
trail T has more edges of M than of F, so both its end edges are in M and its length is odd. Its two ends
are different vertices, because a closed walk of odd length does not exist in a bipartite graph. At an end v of T an edge of M∖F is unpaired, so
m > f and deg_F(v) + 1 ≤ deg_M(v) ≤ a. Exchanging F and M along T leaves degrees at interior passages unchanged and raises
the degree at each of the two ends by 1. The new set satisfies the bounds and has one more edge, a contradiction.

So |F| = S_a, and E∖F has degrees ≤ b and size S_Δ − S_a. A bipartite graph with degrees ≤ n has a proper n-edge-colouring
whose class sizes differ by at most 1 (if two classes differ by 2 or more, swap a component of their union that is a path
with one more edge of the larger class). Apply this to F with n = a and to E∖F with n = b. The class
sizes in F are a integers with spread ≤ 1 and sum S_a; so are δ_1, …, δ_a. Such a multiset is determined by a and the sum,
so the sizes are δ_1, …, δ_a in some order. Likewise the classes of E∖F have sizes δ_{a+1}, …, δ_Δ. Number the classes accordingly. ∎

Two runs cannot be improved to three for general bipartite graphs: the board in Figure 2 of arXiv:2408.04086 has CDS (5,3,1) and
is not CDS-colourable. A proof for three or more runs must use the Young shape.

## How much Theorem 1 covers

`cover.py` counts nonempty diagrams in an n × n box whose CDS has at most two such runs:
n=5: 247 of 251; n=6: 801 of 923; n=7: 2255 of 3431; n=8: 5587 of 12869; n=9: 12363 of 48619 (key `two` in the output; the other keys are a separate, unproved criterion and are not used here).
All of these are inside the box already verified by Chow–Tiefenbruck; the theorem's content is that it has no size limit.

## Reduction to small integer systems

Let λ have p distinct row lengths; split rows into blocks of heights r_i and columns into blocks of widths w_j, so that
block (i,j) lies in λ iff i + j ≤ p − 1 (indices from 0). Split δ into maximal runs with spread ≤ 1, run g having n_g terms with sum s_g.

**Proposition 2.** λ satisfies the conjecture iff there are integers Y_g(i,j) ≥ 0 on the blocks of λ with Σ_g Y_g(i,j) = r_i w_j,
Σ_{i,j} Y_g(i,j) = s_g, Σ_j Y_g(i,j) ≤ n_g r_i, Σ_i Y_g(i,j) ≤ n_g w_j.

*Proof.* Necessity: count the cells of block (i,j) with colours in run g. Sufficiency, in three steps.
(1) View Y_g as a bipartite multigraph on row blocks and column blocks. By de Werra's balanced edge-colouring theorem it has an n_g-edge-colouring in which
every vertex of degree d meets each colour ⌊d/n_g⌋ or ⌈d/n_g⌉ times and the class sizes also differ by at most 1. (For the last part, split each vertex into vertices of
degree n_g and at most one of smaller degree, and use an equitable proper colouring.) This gives one matrix X_c per colour with row sums ≤ r_i,
column sums ≤ w_j and total δ_c, and Σ_c X_c(i,j) = r_i w_j.
(2) For a row block i take the bipartite multigraph colours × column blocks with multiplicities X_c(i,j). Colour c has degree ≤ r_i, column block j has degree r_i w_j.
A balanced r_i-edge-colouring assigns entries to the r_i single rows: each row gets each colour at most once and exactly w_j entries for column block j.
(3) For a column block j take the bipartite graph colours × single rows. Colour c has degree ≤ w_j, and each row in the block's range has degree exactly w_j. A proper w_j-edge-colouring assigns
the entries to single columns, each cell getting one colour, with no colour repeated in a column. ∎

This is the outline-rectangle method of Hilton, used for wide partitions in arXiv:2511.10548; the Open Math Agents repository has a similar block-matrix reduction.
It is not claimed as original. Its use here is that the system size depends on p and the number of runs, not on the size of λ.

## Computation (no counterexample)

`search.py` solves the system of Proposition 2 with HiGHS, and each solution is re-verified in exact integers. When Theorem 1 applies nothing is solved.
Results in `ex3_7.txt`, `r1.txt`, `r2.txt`:

* all diagrams with 3 distinct row lengths and all r_i, w_j ≤ 7, up to transposition (58,996 diagrams, inside a 21 × 21 box): all satisfy the conjecture;
* random samples (repeats possible) with 4–6 distinct row lengths and r_i, w_j ≤ 30, and with 6–10 distinct row lengths and r_i, w_j ≤ 12
  (counts below): all satisfy it.

Sample sizes: 179,802 (153,286 of them not covered by Theorem 1, up to 16 runs) and 83,718 (none covered by Theorem 1, up to 18 runs).
In the exhaustive set 35,711 diagrams are not covered by Theorem 1.

**Solver warning.** HiGHS (scipy 1.18.1) sometimes reports a feasible system as infeasible. First instance: r = [1,4,1,12], w = [12,2,4,1]
(shape 19, 18^4, 14, 12^12), which looked like a counterexample. OR-tools CP-SAT finds an integer solution, so it is not one.
Every "infeasible" from HiGHS was therefore passed to CP-SAT, which found a solution each time (`ok(` in the output).

## Prior art seen

* arXiv:2408.04086 (EJC 32(2) P2.48): all diagrams in a 12 × 12 box; first four parts of the type. Sections 1–3.2 and 5 read; the case analysis of Section 4 not checked.
* Open Math Agents (GitHub lefttosolve2/open-math-agents): Lean files for special cases, among them rectangles, two distinct row lengths, and every nonempty row at least as long as the number of rows;
  a pull request (305843) says it proves Durfee size two. File headers and pull request descriptions were read, the proofs were not checked or built.
  No file there settles the conjecture.
* S. Petkov, preprint on the case λ_1 ≤ 2λ_ℓ (cited by MathWorld): seen only in a search extract.
* arXiv:2511.10548, 2610.29291: searched for the conjecture's name only; both treat wide partitions.
* google-deepmind/formal-conjectures pull request 11680: a different statement (wide partition conjecture); only its description was read.
* Not reachable: Zenodo, the Palomar registry, citation indexes; most GitHub searches hit the rate limit.

Theorem 1 is a short argument with standard tools and may well be known (for example in de Werra's work on edge colourings); no source for it was found.

## What remains

Diagrams whose CDS has three or more runs, i.e. nesting S_{k1}- and S_{k2}-optimal subgraphs in B_λ.
