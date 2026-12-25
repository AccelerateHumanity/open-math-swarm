# Referee report: Conjecture 7.15 of arXiv:2605.09601v2

**Verdict: no flaw found.** The proof is correct, given the cited published theorems (and, for H3 and H4, a finite computation that I repeated with separate code).

## Statement
Compared with the paper (text, and PDF pages 35-37): Definition 7.10, Construction 7.7, Definition 7.12, Construction 7.13 and Conjecture 7.15 (1)-(3) match the write-up, as do Conjectures 1.8 and 5.11. The factor in Definition 7.12 is d_jk d_i/(d_ji d_ik), as used in section 6.

## Steps re-derived by hand
* Inputs F1, F2, F4, F5 compared with the text of Nakanishi-Zelevinsky (1.11), (1.15), (1.16), (2.7) and GHKK 5.5, 5.11; F3 with Hohlweg-Pilaud-Stella Thm 18 (stated for every finite type seed, acyclic or not); F6 with Reading-Speyer 3.26(1), 5.11, 5.12, 5.18. They say what is used. I did not re-prove them.
* Theorem 4.10 of the paper (one order per least element). Uniqueness also follows directly: two flip-equivalent orientations differ by the coboundary of a function h; if both have the unique source x, the sets where h is maximal and minimal must each contain x, so h is constant.
* Lemmas 1, 2, Proposition 3 (new initial seed = flip at the atom, by induction over the connected exchange graph), Corollary 4: correct.
* Lemmas 5-7 (unique cone containing M f - e_i - e_j; star of a codimension-2 cone; lengths 2 and m): correct, also for n=2.
* Lemmas 8, 9, Theorem 10, including the short proof of the Bjorner-Edelman-Ziegler lemma and the dual polygons: correct.
* Mutability: A_k=[0,T_k], bijection between atoms and coatoms, all flips at atoms are again lattices: this meets Definitions 5.1 and 5.2.
* Part (3): the dictionary between weighted quivers and matrices, and the argument that weights are determined up to scaling and reciprocals on components, are correct.
* Section 7: products and I_2(m) are correct.

## Own computation
`referee/check.py` shares no code with the author's programs. It gets Camb(c) by testing the c-sorting word of every element of W, then flips at atoms from every orientation until every base point is reached. It asserts: lattice, (2,m)-polygons for all pairs of covers and of cocovers, AC-correspondences, consistency of the flips, and part (3) with Definition 7.12 for every admissible choice of weights.
All assertions pass for A2, B2, G2, A3, B3, A1xB2, A4, B4, D4, F4, D5, H3 (32 elements, 4 orientations) and H4 (280 elements, |W|=14400, 8 orientations). Part (3) does not apply to H3 and H4. Reflections use rounded floating point; the author's H3/H4 program is exact and agrees.

## Prior art
No earlier resolution found by the tracker and GitHub lookup or by web searches (search extracts only). Partly known: for simply-laced types the lattice property for any seed (Garver-McConville Cor. 4.7), which the write-up credits. Not searched, because blocked here: Zenodo, the Palomar registry, Semantic Scholar.

## Remarks (not flaws)
* The result depends on the cited cluster-algebra theorems and, for H3 and H4, on a computer check. It is not formalised.
* The originals of Bjorner-Edelman-Ziegler and Fomin-Zelevinsky II were not opened by me either. The first is proved in the write-up; from the second only the standard rank-2 facts are used (|b_ij b_ji| <= 3; 4, 5, 6, 8 seeds).
