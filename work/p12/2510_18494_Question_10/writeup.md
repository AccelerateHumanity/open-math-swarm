# FAT colourings with prescribed parameter and prescribed FAT chromatic number

**Source.** L. Beers, R. Mulas, *Fair and Tolerant (FAT) Graph Colorings*, arXiv:2510.18494v3, Question 10:
"Given any k >= 1 and alpha <= 1/(k-1), can we find a graph with FAT coloring number k, admitting a
FAT k-coloring with parameter alpha?"

**Conventions of the paper.** Graphs are finite, simple, connected, with at least 2 vertices. A k-colouring with
nonempty classes V_1,...,V_k is FAT with parameter alpha in [0,1] if every v has alpha deg(v) neighbours in each
class not containing v and beta deg(v) in its own, beta = 1-(k-1)alpha; for k = 1, alpha = 0. chi_FAT(G) is the
largest k for which G has a FAT k-colouring.

**Verdict.** Yes, for every alpha that is possible at all.

**Theorem.** Let k >= 1 and let alpha be real. A graph G with chi_FAT(G) = k and a FAT k-colouring with parameter
alpha exists if and only if either k = 1 and alpha = 0, or k >= 2, alpha is rational and 0 < alpha <= 1/(k-1).

Read literally ("any alpha"), irrational alpha and, for k >= 2, alpha = 0 have to be excluded. These exclusions are
immediate; the content is the existence for all remaining alpha.

## Necessity
For k = 1 use the convention. Let k >= 2. As G is connected and there are two nonempty classes, some edge vw joins
different classes. Then v has alpha deg(v) >= 1 neighbours in the class of w, so alpha > 0, and alpha is a quotient
of two positive integers. The number (1-(k-1)alpha)deg(v) counts neighbours, so it is >= 0 and alpha <= 1/(k-1).

## Lemma
Let G be connected and d-regular on N vertices. If G has a FAT l-colouring with l >= 2 then l | N and l <= d+1.

(The divisibility is Theorem 2.12 of the paper.) *Proof.* As above, a = alpha d >= 1. For i != j count the edges
between V_i and V_j from both sides: a|V_i| = a|V_j|. So all classes have the same size and l | N. Moreover
d = (l-1)a + beta d >= l-1. QED

## Construction
Write alpha = p/q with integers q >= 1, p >= 0 and (k-1)p <= q; for k = 1 take p = 0, q = 1; for k >= 2, p >= 1.
Let r = q-(k-1)p >= 0 and let P be a prime with P >= 2q+2. Put S_m = {±1,...,±m} in Z/P. Since p, r <= q and
2q < P, the sets S_p and S_r have exactly 2p and 2r elements, are symmetric and do not contain 0.

G has vertex set {1,...,k} x Z/P, with (i,x) ~ (j,y) iff
- i != j and y-x is in S_p, or
- i = j and y-x is in S_r.

*FAT k-colouring.* Colour (i,x) by i. Each vertex has 2p neighbours in every other class and 2r in its own, so
G is regular of degree d = 2r+2(k-1)p = 2q. As 2p = (p/q)d and 2r = (1-(k-1)p/q)d, the parameter is alpha.

*Connected.* If k = 1 then r = 1 and G is the cycle C_P. If k >= 2, then p >= 1, so (i,x) ~ (j,x+1) ~ (i,x+2) for
j != i. As P is odd, 2 generates Z/P and each class lies in one component; the edges (i,x) ~ (j,x+1) join the classes.

*No FAT l-colouring with l > k.* Let l >= 2. By the lemma l | kP and l <= d+1 = 2q+1 < P. Hence l is coprime to the
prime P, so l | k and l <= k. Therefore chi_FAT(G) = k. QED

## Checks
- `solution.lean` proves the full equivalence (definitions, statement and proof) in Lean 4 with Mathlib.
- `verify.py` builds G for (k,p,q) = (1,0,1), (2,1,1), (2,1,2), (2,1,3), (2,2,3), (3,1,2), checks degrees and
  connectedness, and decides by exhaustive backtracking for which l >= 2 a FAT l-colouring exists; the maximum is k
  each time (`verify_output.txt`). A search of the next case, (3,1,3), was stopped by its time limit
  without an answer and nothing larger was tried; the proof does not depend on it.

## Prior art and what remains uncertain
- S. Shaebani, *Concerning FAT Colorings of Graphs*, arXiv:2512.11153, settles Question 9 (existence of a FAT
  k-colouring with given rational alpha). It does not determine chi_FAT of its graphs, so not Question 10.
- arXiv:2511.14871, arXiv:2606.22374 and arXiv:2604.21665 treat other questions of the paper; a text search of them
  found nothing on Question 10 (they were not read in full).
- Three web searches and our tracker lookup found no solution. Several GitHub queries were rate-limited, and Zenodo,
  the Palomar registry and Semantic Scholar could not be opened. The argument is short, so an independent solution
  that we did not find is possible.
