# TanglegramReconstruction.reconstruction: exhaustive check up to size 9

**Status: the question stays open. This is finite computational evidence, not a proof.**

Formal statement: `∃ N, 2 ≤ N ∧ ∀ n ≥ N, ∀ T U : Tanglegram (Fin n), T.HasSameMultideck U → T.Isomorphic U`.
Read by hand, the definitions match the source (ordered pair of rooted binary trees, matching = common labels,
cards counted with multiplicity). No edge case or junk value was found that settles the statement.

## Finding
Up to isomorphism, the numbers of tanglegrams, and the groups of non-isomorphic tanglegrams sharing a multideck:

| n | classes | groups sharing a multideck |
|---|---|---|
| 3 | 2 | 1 group of 2 |
| 4 | 13 | groups of 2, 3, 3, 4 |
| 5 | 114 | 3 pairs |
| 6 | 1509 | 4 pairs |
| 7 | 25595 | none |
| 8 | 535753 | none |
| 9 | 13305590 | none |

So any valid N is at least 7 (failure at size 6 is already reported in Section 8 of the source paper), and a counterexample to
"N = 7 works" has size at least 10. This does not bear on whether some N exists.

## Method
- `tg.cpp`: sizes up to 9. Every tanglegram arises by adding a matched pair to a smaller one; classes are separated by a
  64-bit individualisation-refinement hash. The hash is an isomorphism invariant, so an equal multideck always gives an equal
  deck hash. Its number of distinct values equals the exact number of classes at every size (`count.py`, the
  Billey-Konvalinka-Matsen formula), so it separates all classes. No two classes had equal deck hashes for n = 7, 8, 9.
- `exact_check.py`: separate Python program with exact canonical forms and no hashing, sizes up to 7; same results.
- Run: `g++ -O3 -march=native -pthread -o tg tg.cpp && ./tg 9 3 .` (about 8 minutes); `python3 exact_check.py 7`.

## What remains uncertain
No general proof idea survived; the gluing of the two root clades of one tree along the other tree, up to automorphisms, is the obstacle
I could not control. The computation is not checked in Lean. Size 10 (382728552 classes) was not run.

## Sources
Clifton et al., arXiv 2501.13670 (seen through search extracts and quotations in GitHub issues only; not opened): the
case where one tree is a caterpillar, n ≥ 6. Formal-conjectures PR 11459 only adds the statement. Okidoki9903/unsolved-science
issue 4086 poses threshold 7 as a problem and gives no solution. Zenodo, the Palomar registry, Semantic Scholar and arXiv could not be opened.

## Output of exact_check.py (nested pairs; common integers are matched leaves)
```
2 classes 1 shared multidecks: group sizes []
3 classes 2 shared multidecks: group sizes [2]
4 classes 13 shared multidecks: group sizes [2, 3, 3, 4]
5 classes 114 shared multidecks: group sizes [2, 2, 2]
    [((((0, 1), (2, 4)), 3), ((((0, 3), 4), 1), 2)), ((((0, 1), (2, 4)), 3), (((0, (3, 4)), 1), 2))]
    [(((((0, 3), 4), 1), 2), (((0, 1), (2, 4)), 3)), ((((0, (3, 4)), 1), 2), (((0, 1), (2, 4)), 3))]
    [(((((0, 1), 2), 3), 4), (((0, (3, 4)), 2), 1)), ((((0, (1, 4)), 2), 3), ((((0, 3), 2), 1), 4))]
6 classes 1509 shared multidecks: group sizes [2, 2, 2, 2]
    [(((((0, 4), (1, 5)), 2), 3), (((0, 3), 1), ((2, 4), 5))), (((((0, 4), (1, 5)), 2), 3), (((0, 3), 1), ((2, 5), 4)))]
    [((((0, 1), 3), ((2, 4), 5)), ((((0, 4), (3, 5)), 1), 2)), ((((0, 1), 3), ((2, 5), 4)), ((((0, 4), (3, 5)), 1), 2))]
    [((((0, 3), (1, 4)), (2, 5)), (((0, 5), 1), ((2, 3), 4))), ((((0, 3), (1, 4)), (2, 5)), ((0, (1, 5)), ((2, 3), 4)))]
    [((((0, 3), 1), ((2, 4), 5)), (((0, 4), (1, 5)), (2, 3))), ((((0, 3), 1), ((2, 5), 4)), (((0, 4), (1, 5)), (2, 3)))]
7 classes 25595 shared multidecks: group sizes []
```
