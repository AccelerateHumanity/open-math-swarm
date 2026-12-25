# Problem 4.7 of arXiv:2503.09484: non-spider CPET trees need not have prime order

**Source.** Ethan Y. H. Li, *A quantitative way to e-positivity of trees*, arXiv:2503.09484v2, Section 4.

**Problem 4.7.** "Is it true that for any non-spider CPET tree with Delta = 4 the number its vertices is a prime number?"

Definitions (from the paper). A connected partition of a graph is a set partition of the vertex set whose
blocks induce connected subgraphs; its type is the integer partition formed by the block sizes. A graph is
CPET if it has a connected partition of every type (every integer partition of the number of vertices).
Delta is the maximum degree. A spider is a tree with exactly one vertex of degree at least 3.

**Known.** The paper lists all non-spider CPET trees with Delta = 4 and n <= 21: two with 17 and two with 19
vertices. It notes that the spider S(12,10,1,1), with 25 vertices, is CPET, so spiders have to be excluded.

**Verdict.** No. There is a counterexample with 25 = 5^2 vertices.

## The counterexample

T: a path p1 - p2 - ... - p22, two further leaves attached to p13, one further leaf attached to p14.

- T is a tree with 22 + 3 = 25 vertices.
- deg(p13) = 4, deg(p14) = 3, all other degrees are at most 2. So Delta(T) = 4, and T is not a spider.
- T has a connected partition of each of the p(25) = 1958 types.
- 25 is not prime.

**Proof of the third point (finite check).** Deleting any set C of edges of a tree gives a partition of its
vertices into connected blocks, the components. For each of the 1958 integer partitions of 25 the file
`solution.lean` lists such a set C (as a bit mask: bit v is set when the edge from v to its parent is cut, for
the numbering 0..12 = p1..p13, 13 and 14 the leaves at p13, 15 = p14, 16 the leaf at p14, 17..24 = p15..p22).
Lean proves that the components are connected, that their sizes are the numbers computed from C, that the
enumeration of partitions of 25 is complete, and that the 1958 computed types are exactly that enumeration.

Partitions with at least three parts equal to 1 can be seen by hand: use three of these parts for the three extra
leaves and cut the path p1...p22 into the other parts in any order. The other 956 types are covered by the
finite check only; no conceptual argument is given.

## Checks

- `solution.lean`: statement and disproof, accepted by the project's checker
  (id `own_arXiv_2503_09484_Problem_4_7_136b155e`; axioms propext, Classical.choice, Quot.sound only).
- `certs.cpp`: finds the masks by running over all 2^24 edge sets; 0 of 1958 types missing.
- `verify.py`: separate program, working from the definition; it finds a connected partition for each type by
  backtracking and tests every block with networkx. Output: `1958 partitions of 25, all realised`.

## Exhaustive search (computer result, not formalised)

`search.cpp` runs over all trees with 5 <= n <= 25 vertices and Delta = 4 (output: `search_results.txt`).

| n | CPET trees with Delta = 4 | of these not spiders |
|---|---|---|
| 13 | 1 | 0 |
| 17 | 3 | 2 |
| 19 | 3 | 2 |
| 23 | 4 | 3 |
| 25 | 12 | 10 |

There are no CPET trees with Delta = 4 at any other n in this range (none is possible for n < 5). So 25 is the smallest order of a counterexample, and there
are ten counterexamples of that order. The rows n = 17 and 19 agree with Figure 4.1 of the paper. For odd n the
number of trees generated equals the known number of trees on n vertices (104636890 for n = 25); for even n,
trees with two centroids may be generated twice, which does not affect completeness.

## What remains uncertain

- The question for other orders (which n occur, whether infinitely many are composite) is not addressed. Problem 4.8 (n always odd) is not contradicted by the search.
- The minimality of 25 rests on the C++ search.
- Prior art: arXiv (web search extracts), GitHub by paper number, and several public trackers showed no earlier
  answer. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and some GitHub phrase searches
  were rate-limited. The counterexample was first found in this project's scouting run and re-derived here.

## References

- E. Y. H. Li, *A quantitative way to e-positivity of trees*, arXiv:2503.09484.
- F. Tom, *On e-positivity of trees and connected partitions*, arXiv:2409.12934 (seen only through the source paper and search extracts).
