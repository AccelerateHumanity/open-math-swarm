# An accessible configuration of the countable edgeless cube that needs ω² moves

**Source.** J. E. Tisdell, *Solving infinitary Rubik's cubes*, arXiv:2502.01650v1, Section 6, question (6).

**Question (quoted).** "Is the result of Corollary 17 optimal? Clearly the optimal bound is at least ω, but is
there a method which works uniformly in ω·n many moves or less for some n for all accessible configurations?
Perhaps every accessible configuration admits a solution in ω·n for some n but their supremum over all
configurations in nonetheless ω²? Or is there an accessible configuration which requires ω² many moves to solve?"
(Corollary 17: every accessible configuration of the countable edgeless cube is solvable in at most ω² moves.)

**Verdict.** The last alternative holds.

> **Theorem.** For every countably infinite L there is an accessible configuration f of the odd edgeless cube Q_L
> which is solvable in ω² moves and in no smaller ordinal number of moves.

So Corollary 17 is optimal, and the bound ω² is attained by a single configuration. The proof is formalized in
`solution.lean`. The checker accepted it (id `own_arXiv_2502_01650_Section_6_question_6_cff29b95`; axioms propext,
Classical.choice, Quot.sound only). The upper bound for this f is proved there too, so Corollary 17 is not assumed.

## 1. Notation

Take L = {0,1,2,...} (any enumeration of L). For rows a < c let P(a,c) be the union of the two clusters C(a,c),
C(c,a). It has 48 cells, namely the cells with coordinates ±a, ±c, ±∞ in some order. Identify all P(a,c) with one
set Q of signed arrangements of the symbols a, c, ∞ on the three axes; Q splits into two clusters of 24 cells.
A twist acts on P(a,c) only if its layer is ±a, ±c or a face. The action on Q depends only on the axis, the sign and
which of the symbols a, c, ∞ the layer carries. All these actions preserve the two clusters.

R is the face x = +∞. A colouring s : Q → {6 colours} is **good** if each cluster has four cells of every colour
and s is invariant under the half-turn R². Let 𝓕 be the (finite) set of good colourings.

**The configuration.** Choose P : {a<c} → 𝓕 that is **rich**: for every finite set K of rows, every map u : K → 𝓕
and every N there is c > N, c > max K, with P(a,c) = u(a) for all a in K. (Enumerate finite lists over 𝓕 so that
each occurs infinitely often.) Let f be P(a,c) on P(a,c), and solved on all other cells (cross, centre and
diagonal clusters).

## 2. f is accessible, and solvable in ω² moves

**Proposition A.** Let g0, g1 be configurations that agree and are legal outside the sets P(a,c), are good on every
P(a,c), and let g1 be invariant under R². Then some sequence of length ω² leads from g0 to g1.

Applied to (solved, f) and to (f, solved) this gives both claims.

*Words.* Fix a row n. Consider words in letters "slice of row n", "slice of the variable row c", and R². The word
W = [y x y⁻¹, R²], with y a quarter-turn of the row-c slice about the second axis (y-axis) and x the half-turn of the row-n
slice about the first axis (x-axis), acts on Q as a 3-cycle inside one cluster; the sign of the y-layer decides which cluster.
Call a word *pure* if it becomes trivial in either of these cases: the row-n letters are deleted (this uses only
R⁴ = 1), or the row-c letters are deleted (this uses that the row-n x-slice commutes with R²). W is pure, and pure
words are closed under products, inverses and conjugation by arbitrary words. Conjugates of W give all 3-cycles
(p,q,v) of each cluster for a fixed pair p,q (an explicit table of conjugators of length ≤ 3), hence all 3-cycles of
each cluster. A good colouring can be carried to any other one by 3-cycles, reducing the number of wrong cells each time:
if q is wrong, take q' wrong in the same cluster with the colour wanted at q, and a third cell z ≠ q with the colour
now at q; the cycle that brings the colour of q' to q, that of z to q' and that of q to z repairs q and spoils nothing.
So for each pair h = (s,s') in 𝓕² there is a pure word w_h carrying s to s'.

*Stage n.* Concatenate the words w_h over all h in 𝓕². Perform a row-n letter or R² as it stands. Replace a row-c
letter in the section h by a sweep: do it, one after another, for all rows c > n with (g0,g1) on P(n,c) equal to h.
(In the Lean file a letter is performed in three twists whose product is that letter, a trivial letter being
1+1+2 quarter-turns, so that every sweep has length exactly ω; R² is performed as R²R²R².) A stage has length ω·m with
m fixed. On cells with no coordinate ±n, delete the row-n letters. On cells with no coordinate in an active row,
delete the row-c letters. By purity each section acts trivially on both kinds. The remaining cells lie in P(n,c), c > n, and
there exactly the section h = (g0,g1)|P(n,c) acts, turning g0 into g1. So after stage n the configuration is g1 on
P(a,c) for a ≤ n and g0 for a > n.

*Convergence at ω².* A cell whose rows are all < m is in its final state g1 when stage m begins. From then on only
rows ≥ m and R² are twisted. R² leaves g1 invariant, so the colour of the cell is constant from there on. ∎

## 3. f cannot be solved in fewer than ω² moves

Suppose a sequence of length θ < ω² solves f. Continuing with twists of the face R, which fix the solved
configuration, we may assume θ = ω·n. Split it into n blocks of length ω. Colours on P(a,c) are legal at all stages
(illegality persists), so on the finite set P(a,c) the configuration is constant from some time on before each
block limit.

**3.1 Limits.** If a layer is twisted infinitely often in a block, some fixed power of the quarter-turn T occurs infinitely
often, so the block's limit configuration is invariant under that power, hence under T²; if odd powers occur infinitely
often, it is invariant under T.

**3.2 A rich class of rows.** Colour each row a by its type: for every block and every signed axis, whether the slice
±a is twisted infinitely often, and whether by odd powers infinitely often. There are finitely many types. Some class A
of this partition is again rich, with K ⊂ A and c in A. Otherwise each class k has a failing K_k, u_k, N_k; apply
richness to the disjoint union of the K_k, the maps u_k and max N_k; the resulting c lies in some class k, a contradiction.

**3.3 Parallel motion.** Let j be the first block in which rows of A are twisted infinitely often (j = n if there is
none). Let K ⊂ A be finite. In a block before j the slices of the rows in K stop at some time T, and all large c are
untouched before T. So for large c the block moves P(a,c), a in K, first by a permutation depending on a but not on c,
and then by one depending on c but not on a. Hence there is a finite set E, independent of K, such that at the beginning
of block j the state on P(a,c) is P(a,c)∘ρ(a,η) for all a in K, with one η = η(c) in E.

*Diagonal argument.* Take |K| = |E|. Then for some a in K and η in E the following holds: for **every** s in 𝓕 there are
arbitrarily large c in A with P(a,c) = s and η(c) = η. Otherwise choose for each (a,η) a missing s = t(a,η), fix a bijection
κ : E → K, and use richness to find c with P(κ(η),c) = t(κ(η),η) for all η; then η = η(c) gives a contradiction.

If j = n, the final state on P(a,c) is s∘ρ(a,η), which would be the solved colouring for every s in 𝓕. This is absurd
since |𝓕| > 1.

**3.4 The bad block.** Let j < n. Let S be the set of signed axes whose slices are twisted infinitely often in block j for
rows of A (S ≠ ∅), O ⊂ S those with infinitely many odd twists, and F ⊃ G the corresponding sets of faces. Absorb the early part of
the block, which does not depend on c, in π. After it, the state on P(a,c) moves only under the group M generated by
all row-c slices, the row-a slices in O, the squares of the row-a slices in S, the faces in G and the squares of
the faces in F. By 3.1 the limit is invariant under the row-a **and** the row-c slices in O, the squares of those in S,
the faces in G and the squares of those in F (both a and c have the type of A). This contradicts:

**Lemma B.** For every cluster-preserving permutation π of Q and all such S ≠ ∅, O, F, G there is s in 𝓕 such that no
e = s∘π∘ν with ν in M is invariant in this sense.

*Proof.* Every e has four cells of each colour in each cluster. Choose x in S, in O if O ≠ ∅. Let X_w be the 8 cells of
the first cluster with the symbol c on the axis w.

(i) *O or G contains an axis y ≠ x.* If y is in O, then x is in O, the row-a ring about x is monochromatic, and
it shares its colour with a cell of the row-c ring about y outside it. That is 5 cells of one colour in a cluster. If y is in G,
the face y is monochromatic and the half-turn of the row-a ring about x joins one of its cells to a cell of the
opposite face: again 5 cells. So any s works.

From now on O and G only involve the axis x, and therefore M preserves X_x.

(ii) *O ≠ ∅, or G ≠ ∅, or F contains an axis y ≠ x.* Choose s such that every colour occurs once or twice in X_x for
s∘π. This is possible: the two R²-pairs of the first cluster get two colours, with counts (2,2,1,1,1,1) inside π(X_x)
and (2,2,3,3,3,3) outside. The same counts hold for e. If O ≠ ∅, the row-c ring about x gives 4 equal cells in X_x. If
G ≠ ∅, a face on the axis x is monochromatic and disjoint from X_x, so its colour is missing in X_x. If F contains
y ≠ x, the half-turns of the row-c ring about x and of the face y give 3 equal cells in X_x. Each is impossible.

(iii) *O = G = ∅ and F contains only the axis x.* Now M preserves all three sets X_w. Choose w such that π(X_w) contains
one chosen cell of neither R²-pair of the first cluster. Colour the second cluster so that every colour occurs at most twice
on π(φ(X_w)), where φ changes the sign of ∞ and swaps the clusters. Among the ≥ 6 cells of X_w not mapped into an R²-pair
choose three, V, whose φ-images have different colours. Colour the first cluster with counts (3,1,1,1,1,1) on π(X_w), the
triple being π(V), counts (1,3,3,3,3,3) outside, and the R²-pairs monochromatic. Then two disjoint equally coloured
pairs in X_w are impossible for s∘π, hence for e.
 - If w = x, the half-turn of the row-c ring about x gives two such disjoint pairs.
 - If w ≠ x and F ≠ ∅, the half-turns of the row-a ring and of the face, both about x, give two such pairs.
 - If w ≠ x and F = ∅, no face is involved and all of M commutes with φ. The half-turn of the row-a ring about x gives u ≠ u' in
   X_w with e(u) = e(u') and e(φu) = e(φu'). Then ν(u), ν(u') are in V and their φ-images have equal colours,
   contrary to the choice of V. ∎

This proves that no θ < ω² suffices, and with Section 2 the least length is exactly ω².

## 4. Remarks

* By-product of Section 2, relevant to question (2) of the paper: every configuration that is legal, solved on the
  centre, cross and diagonal clusters, balanced on the others and invariant under the half-turn of **one** face is
  accessible in ω² moves. (The paper has this for invariance under all quarter-turn face twists.)
  Question (2) itself is not settled here.
* The proof uses the R²-invariant family and a genuinely global argument on purpose. For configurations whose faces
  are monochromatic in each cluster, heuristics (not proved here) suggest that twisting parallel slices infinitely often gives solutions in ω·n moves,
  so a counting argument over single blocks would not be enough.

## 5. Verification

* `solution.lean`: complete formal proof. `Statement` says: for every countable infinite `L` there is `f` with
  `Accessible f` and `IsLeast {θ | SolvableIn f θ} (ω ^ 2)`.
* `bfs.py`, `gentable.py`: exploratory scripts that found the 3-cycles and the table of conjugators. Lean re-checks the table.
* `parts/`: the same Lean text split into sections; `build.sh` concatenates them.

**What remains uncertain.** The mathematics is machine-checked, and the definitions were compared with the paper.
The statement treats the odd edgeless cube, as defined in the brief. I expect the same proof for the even cube, but did not
write it out. Novelty: web searches, GitHub search and the local tracker copy found no earlier answer. Zenodo, Palomar and
Semantic Scholar could not be opened, and the author's September 2025 seminar slides were seen only as a search extract.

## References

* J. E. Tisdell, Solving infinitary Rubik's cubes, arXiv:2502.01650v1 (2025).
* E. D. Demaine, M. L. Demaine, S. Eisenstat, A. Lubiw, A. Winslow, Algorithms for solving Rubik's cubes,
  arXiv:1106.5736 (the source of the paper's cluster method; not read for this work, not used in the proof).
