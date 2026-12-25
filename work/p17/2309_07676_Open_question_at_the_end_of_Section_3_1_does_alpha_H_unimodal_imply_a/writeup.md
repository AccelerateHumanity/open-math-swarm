# The up operator does not preserve unimodality of the counting function

**Source.** S. Margolis, J. Rhodes, P. V. Silva, *Topics in Boolean Representable Simplicial Complexes*, arXiv:2309.07676, end of Section 3.1: "It remains an open question whether α_H unimodal implies α_{H^up} unimodal. We can show that the implication holds for complexes of the form H = J(n,m,3), but the general case remains open."

**Definitions (Sections 2 and 3).** A simplicial complex is H = (V,H), with V finite and nonempty, H ⊆ 2^V closed under subsets and containing every set with at most one element. H^up = H ∪ {I ∪ {p} : I ∈ H, p ∈ V \ I}. The counting function α_H(k) is the number of k-element faces. It is unimodal if for some m it is weakly increasing up to m and weakly decreasing from m on. (The second condition is misprinted in the paper as "m ≥ i < j"; "m ≤ i < j" is clearly meant.)

**Verdict.** The implication is false. It also fails for boolean representable H.

Two facts are used throughout. A set X is in H^up iff X ∈ H or X \ {p} ∈ H for some p ∈ X. Below, V = M ∪ W with M, W disjoint, |M| = m, |W| = N, n = m + N.

## Example A: 51 points

Let m = 8, N = 43, and let T be a set of 28 triples of M such that every 4-subset of M contains a member of T. For instance, take M = {0,...,7} and split it into residue classes mod 3. The 20 triples that lie in one class, or have two points in class i and one in class i+1, already meet every 4-subset (Turán's construction). Add any 8 more triples. An explicit list is in `solution.lean`.

Let H consist of the empty set, all points of V, all 28 pairs in M, and T. This is a complex, with

α_H = (1, 51, 28, 28), which is unimodal.

Faces of H^up:

- **2 elements:** all pairs, C(51,2) = 1275.
- **3 elements:** the triples containing a pair from M. These are the 56 triples of M and 28·43 = 1204 with one point in W. Total 1260.
- **4 elements:** the sets containing a member of T. These are all 70 four-subsets of M and 28·43 = 1204 with one point in W. Total 1274.
- **5 or more:** none, since H has no face with 4 elements.

So α_{H^up} = (1, 51, 1275, 1260, 1274). Since 1275 > 1260 < 1274, it is not unimodal. ∎

## Example B: a boolean representable H, on 122 points

By Theorem 3.1 of the paper, K^up is boolean representable for every complex K. So it is enough to find K such that H = K^up has a unimodal counting function and H^up does not.

Let m = 10, N = 112, M = {0,...,9}. Turán's construction as above gives 45 triples of M such that every 4-subset contains one. Remove the triple {0,1,3} to get a set T of t = 44 triples. Let q and r be the numbers of 4-subsets and 5-subsets of M containing a member of T. Enumeration gives q = 207 and r = 252 = C(10,5). Let K consist of the empty set, all points of V, all 45 pairs of M, and T.

H = K^up contains all pairs. Its triples are those with at least two points in M, and its 4-element faces are the 4-sets containing a member of T. Hence

- α_H(2) = C(122,2) = 7381
- α_H(3) = C(10,3) + 45N = 120 + 5040 = 5160
- α_H(4) = q + tN = 207 + 4928 = 5135

and α_H = (1, 122, 7381, 5160, 5135), which is unimodal.

H^up contains all triples. A 4-set is a face iff it has at least two points in M, and a 5-set iff it contains a member of T. Hence

- α_{H^up}(3) = C(122,3) = 295240
- α_{H^up}(4) = 45·C(N,2) + 120N + 210 = 279720 + 13440 + 210 = 293370
- α_{H^up}(5) = t·C(N,2) + qN + r = 273504 + 23184 + 252 = 296940

and α_{H^up} = (1, 122, 7381, 295240, 293370, 296940). Since 295240 > 293370 < 296940, it is not unimodal. ∎

With this T, the same construction works exactly for 112 ≤ N ≤ 175 (checked for all N < 1000).

## Verification

- `solution.lean` is accepted by the checker (axioms: propext, Classical.choice, Quot.sound). `Swarm.solution : ¬ Statement` is Example A. The same file proves `Swarm.counterexample_of_form_up`, which is Example B: a K with α_{K^up} unimodal and α_{K^up^up} not. The step "K^up is boolean representable" is Theorem 3.1 of the paper and is not formalized.
- `verify.py` builds both examples as explicit families of sets, checks the axioms of a complex, applies the up operator literally, and counts. Its output agrees with the numbers above.

## Remarks and what remains uncertain

- Neither 51 nor 122 is claimed to be the smallest possible number of points.
- Example A itself is not boolean representable: for a, b ∈ M and w ∈ W, the pair ab is a face but aw and bw are not, which violates the point replacement property that every boolean representable complex has. Example B is needed for that class. The same observation applies to J(16,6,3), which the paper calls a BRSC in Example 3.12. This does not affect the open question or anything above.
- Whether the implication holds for matroids is not addressed here.
- Prior art: no earlier answer was found by web search or in the trackers available to us. The GitHub issue and pull request search was mostly rate-limited, and Zenodo, the Palomar registry and Semantic Scholar's citation lists could not be opened, so novelty is not certain.

## References

1. S. Margolis, J. Rhodes, P. V. Silva, *Topics in Boolean Representable Simplicial Complexes*, arXiv:2309.07676 (Sections 2, 3 and 4.1 read).
2. Turán's construction for the (n,4,3) covering problem, cited from memory. Only the explicit triple systems are used, and their covering properties are checked by enumeration.
