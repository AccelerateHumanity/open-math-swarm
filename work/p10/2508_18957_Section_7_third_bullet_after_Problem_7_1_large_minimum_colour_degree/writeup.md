# Large minimum colour degree does not force a majority 3-partition

**Source.** J. Bang-Jensen, F. Pirot, A. Yeo, *Vertex-partitions of 2-edge-colored graphs*, arXiv:2508.18957v1, Section 7, third question after Problem 7.1.

**Question (verbatim).** "Does there exist an integer k such that every 2-edge-colored graph G in which every vertex v has red and blue degree at least k has a majority 3-partition?"

A majority 3-partition is a partition of V(G) into 3 sets such that, for each colour c, every vertex has at least as many c-edges to vertices outside its own set as to vertices inside it. We allow empty sets, which only makes the negative answer stronger.

**Verdict.** No. For every k there is a finite simple 2-edge-coloured graph with all red and blue degrees at least k and no majority 3-partition. Formally verified in Lean 4 (`solution.lean`, checker id `own_arXiv_2508_18957_Section_7_third_quest_735fad05`).

## Construction

Let k >= 0, p = q = 2k+1, w = 2k+2, s = 2k+3. All that is used is: p odd, q >= 1, w > q, s > max(p,w), and p, q >= k.

Take a set A of 3s-2 = 6k+7 vertices with no edges inside. For every s-subset S of A add new independent sets P, Q, W of sizes p, q, w, with all edges between

- P and Q: red; P and W: red; W and S: red;
- Q and W: blue; P and S: blue; Q and S: blue.

There are no other edges.

**Colour degrees.**

| vertex in | red degree | blue degree |
|---|---|---|
| P | q+w | s |
| Q | p | w+s |
| W | p+s | q |
| A, for each S containing it | w | p+q |

Every vertex of A lies in some S, so all colour degrees are at least k.

## No majority 3-partition

Suppose there is one. Since |A| = 3(s-1)+1, some class, say class 3, contains s vertices of A; let S be such an s-subset, with gadget P, Q, W.

1. *No vertex of P, Q, W is in class 3.*
   - A vertex of P in class 3 has all its s > 0 blue edges inside its class.
   - A vertex of Q in class 3 has at least s blue edges inside and at most w < s outside.
   - A vertex of W in class 3 has at least s red edges inside and at most p < s outside.
2. *Q lies in one class.* So P is contained in classes 1 and 2. As p is odd, one of them, say class m, contains more than p/2 vertices of P; let j be the other. The red neighbours of a vertex of Q are exactly P, so it cannot be in m. Hence Q is contained in class j.
3. *W lies in class m.* The blue neighbours of a vertex of W are exactly Q, which is nonempty and contained in class j. So the vertex is not in j, and it is in m.
4. *Contradiction.* A vertex of P in class m has red neighbours W (w of them, all in m) and Q (q < w of them, all in j), so more red edges inside than outside. Hence no vertex of P is in m, although m contains more than half of P. ∎

## Remarks

- The idea is a weighted blow-up of the authors' own gadget. With p = q = 1, w = 2, s = 3 one gets their 147-vertex graph with the red edge x1x2 of each gadget deleted (W = {x1, x2}, Q = {x3}, P = {x4}, with the colours as in the text of Section 3).
- There is no conflict with Corollary 5.6 of the paper, which gives a balanced majority 3-partition when the maximum degree is at most e^(d/18)/(9d) - 2, d being the minimum colour degree. Here a vertex of A lies in C(3s-3, s-1) gadgets, so the maximum degree is exponential in d, with a larger base. Since d = 2k+1 and s = d+2, the maximum degree is at most C^d for an absolute constant C, so the bound in that corollary cannot be replaced by C^d for that C, nor dropped.
- The questions on complete and on eulerian 2-edge-coloured graphs are not settled by this construction.

## Verification

- `solution.lean` proves `¬ Statement` with only the axioms propext, Classical.choice, Quot.sound. `Statement` quantifies over all finite types, simple graphs and maps from the edge set to two colours, and partitions are maps to `Fin 3`.
- `verify.py` (output in `verify.out`) enumerates all labellings of one gadget with S in one class. It finds no valid labelling for (p,q,w,s) = (1,1,2,3), (1,2,3,4), (3,1,2,4), (3,2,3,4), (3,3,4,5). For (1,2,2,3), where w > q fails, it finds 2, so the test is not vacuous.

## Uncertainty and prior art

No earlier solution was found in the public trackers, in the GitHub searches that answered, or in web searches. Some GitHub queries were refused by rate limits. Zenodo, the Palomar registry and Semantic Scholar (citations) could not be opened from the machine used, so novelty is not certain.

## References

- J. Bang-Jensen, F. Pirot, A. Yeo, arXiv:2508.18957.
