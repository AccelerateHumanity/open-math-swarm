# Correctness check: TanglegramReconstruction.reconstruction (partial claim)

**Verdict: not refuted.** The question stays open; the finite computation is confirmed.

## Independent recomputation
Own program, a different method, no hashing: `work/q01/scratch/verify/tanglegram_correctness/dc.cpp` (output `out9.txt`).
Tanglegrams of size n are the double cosets Aut(L)\S_n/Aut(R) over ordered pairs of tree shapes. Orbits are enumerated
over all of S_n; each card is looked up in the exact class table of size n-1; the sorted lists of n card classes are compared
exactly, across all shape pairs.

| n | classes | groups sharing a multideck |
|---|---|---|
| 3 | 2 | one of 2 |
| 4 | 13 | 2, 3, 3, 4 |
| 5 | 114 | 3 pairs |
| 6 | 1509 | 4 pairs |
| 7 | 25595 | none |
| 8 | 535753 | none |
| 9 | 13305590 | none |

All entries agree with the claim. Sizes 8 and 9 therefore no longer rest on one hash-based program.

## Formal statement
Read by hand: Tanglegram, Isomorphic, CardIsomorphic, HasSameMultideck, restrictClusters, IsBinary. Trees are ordered
(left/right not exchanged), one permutation acts on both trees, cards are counted with multiplicity and cherries are
suppressed on deletion. This is the model computed. So N = 2,...,6 fail (size 6 collisions), hence N >= 7, and a failure of
N = 7 needs size >= 10. Nothing follows about the existence of N.

## Their argument
tg.cpp: the hash is an isomorphism invariant, so equal multidecks force equal deck hashes; "no equal deck hashes" is
therefore a valid proof of no collision once all classes are present, and the class count from the exact formula shows that.
The logic is sound. (count.py was rerun and gives the class counts above.)

## Sources
- Issue 4086 (body read through the GitHub search API) says Section 8 of the paper reports size-six collisions for general
  tanglegrams, and poses threshold seven without a solution. This supports the attribution second-hand.
- PR 11459 (local branch): adds the statement and definitions only.
- Not opened: arXiv full text (search extracts only), Zenodo, Palomar, Semantic Scholar. The searches showed no earlier
  resolution or computation for sizes 7 to 9.
- Not checked in Lean.
