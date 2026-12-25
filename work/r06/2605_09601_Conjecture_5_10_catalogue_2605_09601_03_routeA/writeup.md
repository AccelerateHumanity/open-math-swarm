# Mutable lattices have regular Hasse graphs (Conjecture 5.10 of arXiv:2605.09601)

**Source.** K. Nagano, *Flip of lattices*, arXiv:2605.09601v2, Conjecture 5.10.

**Verdict.** The conjecture is **true**. Complete proof below, formalized in `solution.lean`
(checker id `own_arXiv_2605_09601_Conjecture_5_10_8e2d0fa5`, axioms: propext, Classical.choice, Quot.sound).

**Statement.** Let L be a (finite) mutable lattice. Then in the underlying undirected graph of
Hasse(L) all vertices have the same degree N.

Definitions are those of the paper (3.1, 3.2, 3.11, 3.16, 5.1, 5.2). For an atom a with
AC-correspondence (a,a'), put A = [0,a'], B = [a,1], so L = A ⊔ B, and let L' = μ_a(L), with order ≤'.
Elementary facts about a flip (Lemma 3.4): ≤' agrees with ≤ inside A and inside B; no element of A is
≤' an element of B; the covers of L' are those of L with the A–B covers reversed. So L and L' have the
same undirected Hasse graph, and L' has least element a.

## Proof

**Step 1 (no third atom).** *Let L be locally mutable, a, b, e atoms with e ≤ a∨b. Then e = a or e = b.*
Otherwise let (e,e') be an AC-correspondence. As a and b are not ≥ e, they are ≤ e'. So
e ≤ a∨b ≤ e', which contradicts [0,e'] ∩ [e,1] = ∅.

**Step 2 (wall).** *If b ≠ a is an atom, y = a∨b covers some q ∈ A with q ≥ b.*
Since b is not ≥ a, b ∈ A, while y ∈ B. Take the last cover q ≺ y of a covering chain from b to y.
If q were in B, then q ≥ a, b, so q ≥ y, which is false.

**Step 3 (key).** *Let L be locally mutable, b, b' atoms different from a, and c a cover of a with
c ≤ a∨b and c ≤ a∨b'. Then b = b'.*
Let y = a∨b, y' = a∨b', and take q ≺ y, q' ≺ y' as in Step 2. Let j be the join of 0 and c in the lattice L'.
- 0 ∈ A and 0 ≤' j, so j ∈ A.
- 0 ≤' q (inside A). Also c ≤' y (inside B) and y covers q in L with q ∈ A, y ∈ B, so y ≤' q. Hence c ≤' q
  and j ≤' q. Both are in A, so j ≤ q ≤ y. In the same way j ≤ y'.
- j ≠ 0: otherwise c ≤' 0. A ≤'-chain from c ∈ B to 0 ∈ A crosses from u ∈ B to v ∈ A with c ≤ u, v ≺ u, v ≤ 0;
  so v = 0 and u ≥ a is an atom, thus u = a and c ≤ a, which is false.

So there is an atom e ≤ j of L. As j ∈ A, e ≠ a. Since e ≤ a∨b and e ≤ a∨b', Step 1 gives e = b and e = b'.

**Step 4 (degrees).** *If L is locally mutable, deg(0) ≤ deg(a) for each atom a.*
The neighbours of 0 are the atoms. The neighbours of a are 0 and the covers of a. Send a to 0, and each atom
b ≠ a to some cover of a below a∨b (one exists as a < a∨b). By Step 3 this is injective.

**Step 5 (conclusion).** Let L be mutable and 0 = x_0 ≺ x_1 ≺ ... ≺ x_k = x a covering chain in L. Define L_0 = L and
L_{i+1} = the flip of L_i at x_{i+1}. By induction, L_i has least element x_i and the same undirected Hasse graph
as L; so x_{i+1}, a neighbour of x_i, is an atom of L_i. L_i is locally mutable because L is mutable, so this
flip is a mutation. In L_{i+1} the least element is x_{i+1} and x_i is an atom. Step 4 for L_i gives
deg(x_i) ≤ deg(x_{i+1}), and Step 4 for L_{i+1} gives deg(x_{i+1}) ≤ deg(x_i). So deg(x) = deg(0) for all x. ∎

## Remarks

- The maps in Step 4 are therefore bijections: each cover c of an atom a lies below a∨b for exactly one atom b ≠ a,
  and exactly one cover of a lies below each a∨b. (Counting: two covers below one a∨b would allow two choices of the
  injection with the same finite target, both surjective, which Step 3 forbids.)
- Local mutability alone gives only deg(0) ≤ deg(a). The reverse inequality uses local mutability of μ_a(L).
- The converse of the conjecture is false (paper, Figures 27 and 28).

## Checks

- `solution.lean` contains the definitions, the statement and the full proof. There, posets are `PartialOrder` structures
  on a `Fintype` in `Type`; flips are allowed with an empty side, as in the printed Definition 3.1 (such a flip changes nothing).
- `check.py` (output `check.log`) verifies mutability directly, by exploring all flips at atoms, and tests Step 3 and
  the conclusion on Boolean cubes of dimension 1 to 4, four polygons, the weak orders of S_3 and S_4, and the Tamari lattices with
  5, 14 and 42 elements. This also shows that the hypothesis is not vacuous.

## Prior art

No proof or counterexample was found by web searches (title, author, content) or in the local tracker copies.
Most GitHub queries were rate-limited. Zenodo, the Palomar registry and Semantic Scholar could not be reached.
So novelty is not certain.

## References

- K. Nagano, Flip of lattices, arXiv:2605.09601v2 (July 2026).
