# Problems 4.8 and 4.6 (first question) of arXiv:2503.09484 have negative answers

**Source.** "A quantitative way to e-positivity of trees", arXiv:2503.09484v2, Section 4, Problems 4.6 and 4.8.

**Definitions.** A connected partition of type lambda = (l1,...,lk) of a graph is a partition of its vertex set into
sets of sizes l1,...,lk, each inducing a connected subgraph. A tree on n vertices is CPET if it has a connected
partition of every type lambda, for all partitions lambda of n. (Elsewhere such trees are called *arbitrarily vertex
decomposable*, *arbitrarily partitionable* or *decomposable*.) S(a,b,c,d) is the spider with four legs of these lengths.

- Problem 4.8: is the number of vertices of every CPET tree with maximum degree 4 odd?
- Problem 4.6: does every CPET tree with maximum degree 4 have a degree-4 vertex adjacent to at least two leaves?
  Moreover, does it have exactly one vertex of degree 4?

**Verdict.** The spider **S(16,12,2,1)**, on **32** vertices, is CPET. Its only degree-4 vertex, the centre, is adjacent to
exactly one leaf. So the answer to Problem 4.8 and to the first question of Problem 4.6 is no.
The second question of 4.6 (exactly one vertex of degree 4) is not treated here.

## Proof

T = S(16,12,2,1) has 1+16+12+2+1 = 32 vertices, centre of degree 4, neighbours of the centre on legs of lengths
16, 12, 2, 1; only the last is a leaf. It remains to check every partition lambda of 32.

Lemma. T has a connected partition of type lambda iff one part can be removed from lambda ("the centre part") and the
others distributed over four bins of capacities 16, 12, 2, 1 with no bin overfull.

Proof. In a connected partition the block of the centre meets each leg in an initial segment (seen from the centre);
the other blocks are subpaths of the legs and fill the rest of each leg. Conversely, lay the parts of each bin along
the leg from its outer end; what is left is connected, contains the centre, and has 32 minus the sum of the other
parts, that is, the size of the removed part. QED

There are 8349 partitions of 32, and the bin condition holds for each of them (finite check). It was made
1. by `verify.py` (dynamic programming over all bin loads for every partition: 0 types missing; the same program
   confirms the known examples S(6,4,1,1), S(12,10,1,1), S(5,3,2));
2. in Lean 4 with Mathlib, by a different, backtracking search run by the kernel, with soundness of the search and
   completeness of the enumeration of partitions proved. `solution.lean` proves the negation of Problem 4.8,
   `solution46.lean` the negation of Problem 4.6 through its first question. No axioms beyond propext,
   Classical.choice, Quot.sound; no native_decide. Checker ids: own_arXiv_2503_09484_Problem_4_8_2daac3dd and
   own_arXiv_2503_09484_Problem_4_6_60eb25af.

## How it was found; smallest orders (computer result, not in Lean)

If a tree is CPET and v has degree 4 with branches of sizes a,b,c,d, then S(a,b,c,d) is CPET: the blocks not containing v
lie inside branches, so the sizes fulfil the bin condition of the Lemma. A degree-4 vertex of a CPET tree is adjacent
to a leaf (Barth-Fournier; Tom, arXiv:2409.12934, Theorem 1.5). So a CPET tree having a degree-4 vertex with only
one leaf neighbour exists on n vertices iff a CPET spider S(a,b,c,1), a>=b>=c>=2, does.

`sieve.cpp` rejects a spider only when it finds a missing type, of the form (d^m, at most three further parts).
Run as `sieve 7 40 f` it goes through all these spiders with n <= 40 and rejects all except
S(15,12,2,1) (n=31), S(16,12,2,1) (n=32) and S(21,12,2,1) (n=37). The first two pass the exact check over all partitions
(`verify.py`). So 31 is the smallest order at which the first question of 4.6 fails for every degree-4 vertex, and 32 is
the smallest order of a counterexample to 4.8 (for even n the type (2^(n/2)) forbids two leaves at one vertex).
This agrees with the paper's search up to n = 21. The spider n=37 was not checked over all partitions here.

## Prior art and what remains uncertain

- Tom (arXiv:2409.12934) constructs infinitely many CPET spiders, all with two legs of length 1.
- Under the name "arbitrarily vertex decomposable" these trees were studied by Hornak, Wozniak, Barth, Fournier, Ravaux,
  Marczyk, Cichacz and others. Search extracts of lecture slides by M. Wozniak ("Arbitrarily vertex decomposable
  graphs") say that such 4-spiders with "a2 = 3" exist. In the notation of the slides the example 2,2,5,7 suggests
  that each a_i counts the centre, so this would be a spider with legs 1 and 2, which already answers the first question
  of 4.6. The extracts also mention one known tree with two vertices of degree four, which would answer the second
  question. The slides could not be opened from this machine, so none of this is confirmed. No statement about even
  order was found, but the original papers of that literature could not be read in full, so novelty is not certain.
- Zenodo, Semantic Scholar and the Palomar registry could not be searched; GitHub issue search was partly rate-limited.
- The example does not touch the e-positivity conjecture itself: spiders with four legs are not e-positive (Tom, Thm 1.6).

## References
- arXiv:2503.09484; F. Tom, arXiv:2409.12934.
- D. Barth, H. Fournier, A degree bound on decomposable trees, Discrete Math. 306 (2006) (seen in extracts only).
