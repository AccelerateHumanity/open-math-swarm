# Induced odd cycles in planar graphs: Conjecture 2 of arXiv:2607.09624 is false

**Source.** "The maximum number of odd cycles in planar graphs forbidding shorter odd cycles" (Wang, Győri, He), arXiv:2607.09624, Conjecture 2. For large n it is the odd case (cycle length at least 7) of Conjecture 3 of M. Savery, arXiv:2108.00526.

**Statement.** For k >= 3, the maximum number of induced copies of C_{2k+1} in a planar graph on n vertices is h_k(n). This value can be attained by evenly blowing up k pairwise non-adjacent vertices in a C_{2k+1}. Here h_k(n) = max{x_1...x_k : x_1+...+x_k = n-k-1, x_i positive integers}.

**Verdict.** False, for every k >= 3 and every n >= 4k+2. The Lean file `solution.lean` proves this for every k >= 3 and n >= 6k+2, so the version "for n sufficiently large" fails too. The leading term (n/k)^k is not affected, and neither is Theorem 1 of the paper (shorter odd cycles forbidden): the graphs below contain triangles.

## Construction

Let x_1,...,x_k >= 1. Take hubs H_0,...,H_k and disjoint classes V_1,...,V_k with |V_i| = x_i. Join every vertex of V_i to H_{i-1} and H_i, and join H_0 to H_k. This is the blow-up of C_{2k+1}. Choose y in V_1 and z in V_k, and add one vertex w adjacent to exactly H_0, H_k, y, z. Then n = x_1+...+x_k + k + 2.

**Planarity.** Straight-line drawing (k >= 3):

- H_0 = (0,0), H_k = (2k,0), H_i = (2i,2) for 0 < i < k;
- the vertices of V_i have abscissa 2i-1; y = (1,1), z = (2k-1,1), all others have distinct heights >= 2 within their class;
- w = (k,1).

Two hub-class edges lie in vertical strips of width 1. In different strips they can meet only on a common boundary line, at a common end; in the same strip they share a hub and have different slopes, or are equal. On these edges the height is at least x for x <= 1, at least 2k-x for x >= 2k-1, and at least 1 between, where it equals 1 only at y and z. The edge H_0H_k has height 0. The edges wH_0 and wH_k have heights x/k and (2k-x)/k, below the hub-class edges except at H_0 and H_k. The edges wy and wz have height 1 and touch the hub-class edges only at y and z. The five edges H_0H_k, wH_0, wH_k, wy, wz meet each other only at common ends. So there are no crossings.

**Induced (2k+1)-cycles.** Three disjoint families:

- (A) H_0 v_1 H_1 v_2 ... v_k H_k with v_i in V_i: x_1 x_2 ... x_k cycles. They avoid w and are induced as in the blow-up.
- (B) w H_0 v_1 H_1 ... v_{k-1} H_{k-1} z with v_1 != y. The length is 1 + k + (k-1) + 1 = 2k+1. The neighbours of w are H_0, H_k, y, z; H_k and y are not on the cycle, so w has degree 2 there. The neighbours of z are H_{k-1}, H_k, w, so z has degree 2 as well. All other adjacencies are those of the blow-up. There are (x_1-1) x_2 ... x_{k-1} such cycles.
- (C) The mirror image, w y H_1 v_2 ... v_k H_k with v_k != z: x_2 ... x_{k-1} (x_k-1) cycles.

The vertex set determines the family (is w present, is H_0 present) and the v_i, so these are different induced copies. The number of induced C_{2k+1} is therefore at least

  x_1...x_k + (x_1 + x_k - 2) x_2...x_{k-1}.

## Comparison with h_k(n)

Let n >= 4k+2, so n-k-2 >= 3k. Choose the x_i with sum n-k-2 as equal as possible. Let m >= 3 be the smallest size, so x_i is m or m+1, and let P = x_1...x_k. The sum allowed in h_k(n) is n-k-1, one more. A product with given sum is largest when the parts differ by at most 1, so h_k(n) comes from raising one part of size m to m+1: h_k(n) = P + P/m.

The construction gives P + (x_1+x_k-2)P/(x_1x_k), so it is enough that m(x_1+x_k-2) > x_1x_k.

- x_1 = x_k = m: 2m-2 > m, true for m >= 3.
- One is m and the other m+1: 2m-1 > m+1, true for m >= 3.
- Both are m+1: 2m^2 > (m+1)^2, true for m >= 3 (18 > 16; then 2m^2-(m+1)^2 increases).

Hence the count exceeds h_k(n) for every k >= 3 and n >= 4k+2. QED

For n = km+k+2 this gives m^k + 2(m-1)m^{k-2} against m^k + m^{k-1}.

## Checks

- `verify.py` builds the graphs, tests planarity with networkx and counts induced cycles by direct search. The count equalled the formula in all 21 cases tried: k=3, n=14..26; k=4, n=18..23; k=5, n=22, 23. Examples: k=3: 39 > 36 (n=14), 427 > 392 (n=26). k=4: 117 > 108 (n=18). k=5: 351 > 324 (n=22).
- A smaller single example for k=3: the graph on 10 vertices with edges 12 23 14 34 45 06 26 37 67 08 58 78 09 19 59 is planar and has 10 induced 7-cycles, while h_3(10) = 8. This is a computer count, not in the Lean file.
- `solution.lean` was accepted by the project's checker as a disproof (axioms: propext, Classical.choice, Quot.sound). Planarity is defined there by drawings with simple arcs in the plane, and an induced copy is a vertex set whose induced subgraph is isomorphic to `cycleGraph (2k+1)`. `Statement` is the first sentence of the conjecture in its weakest reading (n large in terms of k); `not_all_n` refutes the reading for all n >= 2k+1. The theorem `beats` gives the graphs for all k >= 3, n >= 6k+2. It starts from an optimal choice for h_k(n) and lowers a middle part by one, which is simpler to formalize than the argument above and costs the larger bound on n.

## What remains open

The true maximum is not determined, and this construction is not claimed to be optimal. Whether the maximum is (n/k)^k + o(n^k) also remains open here.

## Prior work searched

No correction, counterexample or better construction was found in the project's prior-art lookup, web searches, or the text of 2607.09624, 2108.00526 and 2110.07319. arXiv:2608.13162 concerns copies that need not be induced, so it does not settle this. The GitHub issue search by paper number was rate limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so novelty is not certain.

## References

- arXiv:2607.09624 (the source).
- M. Savery, arXiv:2108.00526 (Conjecture 3), and arXiv:2110.07319 (induced 6-cycles).
- Ghosh, Győri, Janzer, Paulos, Salia, Zamora, arXiv:2004.01162 (induced 5-cycles).
- arXiv:2608.13162 (odd cycles, not necessarily induced).
