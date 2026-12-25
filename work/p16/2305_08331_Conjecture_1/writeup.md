# The Halin Turán number of the 6-cycle: Conjecture 1 of arXiv:2305.08331 is false

**Source.** A. Paulos, *On the Halin Turán number of short cycles*, arXiv:2305.08331v3, Conjecture 1.

**Statement.** A Halin graph is H = T ∪ C, with T a tree in which every non-leaf has degree at least 3, embedded in the plane, and C a cycle through all leaves of T such that H is planar. ex_H(n, C_6) is the maximum number of edges of an n-vertex Halin graph with no 6-cycle as a subgraph. Conjecture 1: for n ≥ 21, ex_H(n, C_6) ≤ (8/5)(n − 1).

**Verdict.** False. There is a C_6-free Halin graph with 32 vertices and 50 edges, and 50 > 49.6 = (8/5)·31.
The disproof at n = 32 is checked in Lean (`solution.lean`).

## Notation

A Halin graph with n vertices and L leaves has n − 1 + L edges, so the conjecture says L ≤ 3(n−1)/5.
We write a plane tree, rooted at a non-leaf, as a bracket string: `.` is a leaf, `( ... )` a non-leaf with its children in order; the outermost bracket (the root) is omitted. The outer cycle joins consecutive dots, and the last to the first.

## The counterexample

    ((((....)(((..).)(.(..)))(...))((..).)).)..        n = 32, L = 19, 50 edges

Numbered in preorder, 0 to 31, its tree has parent list (vertices 1 to 31)

    0 1 2 3 4 4 4 4 3 9 10 11 11 10 9 15 15 17 17 3 20 20 20 2 24 25 25 24 1 0 0

and its outer cycle is 5 6 7 8 12 13 14 16 18 19 21 22 23 26 27 28 29 30 31 (5).
All non-leaves have degree at least 3. `verify.py` enumerates cycles directly: 9, 7, 7, 0, 8, 16 cycles of length 3, 4, 5, 6, 7, 8. So there is no 6-cycle. The Lean proof checks the same graph in the kernel, with an explicit straight-line plane drawing.

## Failure for every n ≥ 42

**Lemma (states).** Let X be the part of H formed by a rooted plane subtree with root v, first leaf a, last leaf b, and the outer edges between its leaves. X is joined to the rest of H by exactly three edges: at v, at a and at b. A cycle not inside X and not disjoint from X uses exactly two of them, so it meets X in one path between two of v, a, b. Hence whether H has a 6-cycle outside X depends on X only through the sets of lengths (at most 5) of v–a, v–b and a–b paths in X. We call this triple the state of X. If X has no 6-cycle and is replaced by a 6-cycle-free X' with the same state, H remains C_6-free.
(When X is a single leaf, a = b = v and the state is ({0},{0},{0}).)

**Pump.** Let S be a 6-cycle-free subtree with path lengths v–a {1,3,4}, v–b {4,5}, a–b {5} (bit masks 26, 48, 32). Then

    pump(S) = (.(..(.( S ....))))

is 6-cycle-free and has the same state (checked in `family.py`). It has 12 more vertices and 8 more leaves, so 20 more edges, whereas (8/5)·12 = 19.2. By the lemma it can be repeated without limit inside any C_6-free Halin graph that contains such an S, and a violation of the conjectured bound persists.

`family.py` lists explicit trees containing S for n = 42, ..., 53, with 66, 68, 69, 71, 72, 74, 76, 78, 79, 81, 82, 84 edges. All of them exceed (8/5)(n−1), except the one with n = 46 (72 edges, equality), which exceeds it after one pump (n = 58, 92 edges). For n = 46 the tree `(((((....)(((....)(((..).)(.(..))))(....)))(....))((..).)).)..` has 73 > 72 edges. So the bound fails for every n ≥ 42. As a cross-check, the first three pumps of each tree were also tested for 6-cycles by direct enumeration.

It also fails for n = 33, 34, 37, 38, 39, 40, with 52, 53, 58, 60, 62, 63 edges (trees in the output of `dp.py 6 45`; each checked by `verify.py`).

Consequently ex_H(n, C_6) ≥ (5/3)n − O(1).

## Computed results (not formalized)

`dp.py` computes ex_H(n, C_6) exactly by dynamic programming over states, adding children from left to right. A partial state is (root–first-leaf lengths, root–last-leaf lengths, first–last lengths avoiding the root, all first–last lengths).

* Among n ≥ 21 the bound holds exactly for n = 21, ..., 31, 35, 36, 41 (at n = 23 the search finds no C_6-free Halin graph). So 32 is the least counterexample.
* Only 613 tree states occur over all n. The maximum of 3L − 2n over them is a finite fixed point, with value 2 for closed graphs (`pump.py`). So by computation ex_H(n, C_6) ≤ (5n − 1)/3 for all n where a C_6-free Halin graph exists, and with the pump lim ex_H(n, C_6)/n = 5/3. The constant 8/5 should be 5/3.

Checks of the program: with C_4 in place of C_6 it reproduces the values of the paper's Theorem 3 for n = 16, 17, 18, 19; for cycles C_4, C_5, C_6, C_7 and n ≤ 13 it agrees with `brute.py`, which enumerates all plane trees and all cycles.

## Lean

`solution.lean` defines planarity topologically (vertices are points, edges are simple arcs that meet only in common ends), Halin graphs as in the paper, and ex_H as a supremum, and proves the negation of the conjecture from n = 32. Accepted by the checker, id `own_arXiv_2305_08331_Conjecture_1_1ca75271`, axioms propext, Classical.choice, Quot.sound only. The claims for other n are not formalized.

## What remains uncertain

The disproof itself is complete. The exact values and the upper bound (5n−1)/3 rest on our program. The prior-art search found no earlier solution, but Zenodo, the Palomar registry and Semantic Scholar could not be opened and part of the GitHub search was rate-limited.

## Files

`dp.py K N` (exact values), `verify.py` (direct check of a tree), `brute.py` (test of the program), `slope.py`, `pump.py` (all n at once), `dp_marked.py 6 56 > dpm.log`, then `family.py` (infinite families), `coords.py` (drawing used in Lean), `solution.lean`.

## References

* A. Paulos, On the Halin Turán number of short cycles, arXiv:2305.08331.
* J. A. Bondy, L. Lovász, Length of cycles in Halin graphs, J. Graph Theory 9 (1985) 397–410 (cited there; not consulted).
