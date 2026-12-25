# Eternal domination and Cartesian products (partial results; the question stays open)

Target: `EternalDomination.eternal_domination_boxProd`:

    ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W),
      eternalDominationNumber G * eternalDominationNumber H ≤ eternalDominationNumber (G □ H)

The formal definition is the standard one-guard-moves model (configurations are sets, a guard moves along an edge to the attacked unguarded vertex). The family {univ} shows the infimum is over a nonempty set, and the empty graph has value 0, so there is no edge case that settles the statement. It is Problem 10.7 of the survey arXiv:1407.5228 (read there), attributed to Klostermeyer and Mynhardt.

Write g(G) for the eternal domination number, a(G) for the independence number, t(G) for the clique cover number. Known: a ≤ g ≤ t.

## 1. Tools

**Monotonicity.** If S ⊂ V(G), then g(G) ≥ g(G[S]). Proof. Let F be an eternal family for G with all members of size N = g(G) (moves preserve size, so restrict to one size). Let M = max |D∩S| over D in F, and F' = {D∩S : D in F, |D∩S| = M}. For D with |D∩S| = M and an attack at v in S\D, the answer moves a guard from u; if u were outside S, the new member of F would have M+1 guards in S. So u is in S, and F' is eternal for G[S]. Hence g(G[S]) ≤ M ≤ N.

**Additivity.** g(A ⊔ B) = g(A) + g(B). "≤" is clear. For "≥", take the members of F reachable from one D; the number of guards in A is constant along moves, and the traces on A form an eternal family for A; likewise for B.

## 2. Theorems

**Theorem A.** g(G □ H) ≥ a(G) g(H), and symmetrically. So the inequality of the target holds whenever g(G) = a(G) or g(H) = a(H), in particular if G or H is perfect.
Proof. For a maximum independent set I of G, the subgraph induced on I × V(H) is a(G) disjoint copies of H. Use the two tools.
(For the strong product this inequality is stated in the abstract of Driscoll, Klostermeyer, Krop, Magnant and Taylor, AKCE J. 17 (2020) 708-712.)

**Theorem B.** t(G □ H) ≥ t(G) t(H). So the inequality holds whenever g(G □ H) = t(G □ H): a counterexample must have g < t on the product.
Proof. Every clique of G □ H lies in one copy of G or one copy of H. Take an optimal partition of the vertices of G □ H into cliques, each labelled vertical (Q × {h}) or horizontal ({x} × Q). Let c_x be the number of horizontal cliques in {x} × H and m_h the number of vertical ones in G × {h}. Fix a partition T_1,...,T_k of V(G) into k = t(G) cliques. Let U_j be the set of h for which T_j × {h} is entirely covered by vertical cliques. For h not in U_j some (x,h) with x in T_j is covered horizontally, so the projections to H of the horizontal cliques at x in T_j cover V(H) \ U_j; adding singletons, (sum of c_x over x in T_j) + |U_j| ≥ t(H). Sum over j: (sum of all c_x) + sum_h r_h ≥ k t(H), where r_h is the number of j with h in U_j. The r_h cliques T_j with h in U_j have union covered by m_h cliques of G; since the T_j form an optimal cover, r_h ≤ m_h. So t(G □ H) = sum c_x + sum m_h ≥ t(G) t(H).

**Theorem C.** The inequality holds whenever a(G) ≤ 2 and a(H) ≤ 2.
Proof. By Theorem A assume g > a for both. Then a = 2 (a = 1 means complete, g = 1), and g = 3 by the Klostermeyer-MacGillivray bound g ≤ a(a+1)/2. As t ≥ 3, the complement of G is triangle-free and not bipartite, so its shortest odd cycle is induced and has length p ≥ 5; G contains the induced complement of C_p. Likewise H contains the complement of C_q; let p ≤ q. In the product of these two graphs take the 2p vertices (i, i) and (i, i+1) for i in Z_p, with second coordinates i, i+1 taken in Z_q for i = 0..p-1. Pairs with the same i are nonadjacent, since i, i+1 are nonadjacent in the complement of C_q. If i ≠ j, adjacency needs i, j adjacent in the first factor, that is not consecutive mod p, and equal second coordinates; but {i,i+1} and {j,j+1} then are disjoint. (For p < q the pairs i = 0 and j = p-1 are consecutive mod p, so not adjacent in the first factor.) So the set is independent and g(G □ H) ≥ 2p ≥ 10 > 9.

**Theorem D (computer-assisted).** The inequality holds for all G, H with at most 10 vertices each.
Reduction. Delete vertices from G as long as t does not drop, getting an induced G0 with t(G0) = t(G), vertex-critical for t; same for H0. Components of G0 are vertex-critical. By the tools, g(G □ H) ≥ sum over component pairs of g(G_i □ H_j).
Enumeration. nauty-geng lists all connected graphs on at most 10 vertices (11,716,571 on 10). Those that are vertex-critical for t: K_1, and 1, 0, 8, 7, 353, 5159 graphs on 5, 6, 7, 8, 9, 10 vertices (none on 2, 3, 4). For all of them g was computed as a greatest fixed point: g = t, except two graphs on 10 vertices (graph6 `IEhbtj{ro`, `IEhbtn{ro`) with a = g = 3, t = 4.
Consequently sum_i g(G_i) ≥ g(G): if G0 is not exceptional, the sum is t(G0) = t(G) ≥ g(G); if it is, G0 = G. Same for H.
Pairs with a K_1 give g(G_i □ K_1) = g(G_i). For all 15,282,156 unordered pairs of the 5528 nontrivial graphs an independent set of size at least t(G_i) t(H_j) in the product was found and checked, which gives g(G_i □ H_j) ≥ t t ≥ g g, with four exceptions: C_5 □ H for H = `H?bDJqU`, `I?bDJrUZO`, `I?qdRI\Mo`, `ICQeK\wpg` (t(H) = 5, a(H) = 4), where only 14 was found and 15 is needed.
For these four: attack the unguarded vertices of an independent 14-set I one after another. A guard standing on I is never the one that answers, so all of I ends up occupied, and g ≥ 14. If there are exactly 14 guards, they now stand exactly on I. An exhaustive search from I shows that the attacker forces an unanswerable attack within 3 more attacks. Hence g(C_5 □ H) ≥ 15.

## 3. How it was checked

Scripts in `work/q03/scratch/Wikipedia_EternalDomination/`: `crit.cpp` (critical graphs, g), `prod.cpp` (independent sets, each re-verified vertex by vertex), `game.cpp` (attacker search), `check_game.py` (separate Python implementation of the attacker search, same outcome for all four graphs). The enumeration in `crit.cpp` and `prod.cpp` has no second implementation. Nothing here is verified in Lean.

## 4. What remains uncertain

The target itself is open as far as the reachable sources show; Theorems A-D do not decide it. For pairs with larger ratio g/a an independent set no longer suffices, as the four pairs with C_5 show. No claim of novelty is made for A-D: the full text of the AKCE paper could not be opened, only search extracts. Zenodo and the Palomar registry were blocked; some GitHub searches hit the rate limit.
