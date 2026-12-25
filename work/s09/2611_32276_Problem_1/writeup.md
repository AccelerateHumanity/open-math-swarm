# Problem 1 of arXiv:2611.32276 (I. Allie): already solved

**Statement.** Graphs are finite, simple, cubic, bridgeless and not 3-edge-colourable ("snarks" in the paper, with
no connectivity or girth condition). r(G) is the least number of edges whose deletion makes G 3-edge-colourable;
w'(G) is the least number of odd components of an even factor (isolated vertices count). Theorem 1 of the paper:
w'(G) < 2r(G). Problem 1: is this bound asymptotically sharp?

**Verdict: already solved, answer YES.** Arush Wadhawan (GitHub SoulSniper-V2), with AI agents, repository
https://github.com/SoulSniper-V2/weak-oddness-sharpness, commit 09a62b174deb705eb9da632c4c11d51fad24edda
(27 November 2026). For every R >= 2 and every girth bound there is a connected snark with r = R and
w' = oddness = 2R-2. The witnesses for R >= 3 are chains of R-2 copies of a 28-vertex block of Fiol, Mazzuoccolo
and Steffen. The repository also claims that the attainable pairs (r,w') are exactly those with r >= 2, w' even and
r <= w' <= 2r-2.

What was checked here: the written proof for the chain family (Theorem A before the girth lift) was read and no gap
was found, except that its explicit matchings and colourings (Appendix A) were not re-checked. The Lean specification
was read and agrees with the paper's definitions. The Lean development was NOT compiled here, and the pair
characterization (Theorem B) was not checked. The author says that no human referee has checked the full proof.

## Independent confirmation by a different, shorter construction

This was found before the repository was located. It is not claimed as a new result.

**Lemma.** Let G be a connected bridgeless simple cubic graph, S a set of s >= 2 edges such that G-S is
3-edge-colourable, and suppose every even factor of G has at least w odd components. Then there is a connected
bridgeless simple cubic graph G' with the same properties for s' = 3(s-1), w' = 3w-2.

*Construction.* Let e = xy be in S. Take three copies of G-e, two new vertices u, v, and join u to each x_i and v to
each y_i. G' is simple and cubic. It is connected and bridgeless: G-e is connected; a path in G-f that uses e can be
rerouted through u, another copy and v; and each new edge lies on a cycle through two copies.

*Colouring.* Fix a 3-edge-colouring of G-S with colours in Z/3. At x at most two edges are coloured, so some colour a
is missing there; similarly b is missing at y. In copy i add i to all colours, and give x_i u the colour a+i and
y_i v the colour b+i. The result is proper after deleting the three copies of S-{e}, which is 3(s-1) edges.

*Even factors.* Let F be an even factor of G'; its degrees are 0 or 2. The degree sum of F over copy i is even, so F
contains both of x_i u, y_i v or neither. Say copy i is active if it contains both. As deg_F(u) is 0 or 2, there are
0 or 2 active copies. Restrict F to copy i and add e when i is active. This is an even factor of G, so it has at least
w odd components, of which at most one contains e. All others are components of F lying inside copy i. Hence F has at
least 3w-2 odd components. QED

*Conclusion.* The Petersen graph has s = 2, w = 2. Indeed, an even factor with no odd component has no isolated
vertex, so it is a union of even circuits, which together with its complementary perfect matching gives a
3-edge-colouring. So w >= 1, and the number of odd components is even because the order is even. The relation
w = 2s-2 is preserved by the lemma, since 3(2s-2)-2 = 2(3s-3)-2, and s runs through 2, 3, 6, 15, 42, ...,
that is s = (3^n+3)/2, w = 3^n+1. Each such graph has w' >= 2s-2 > 0, so it is not 3-edge-colourable. With r <= s,

  w'(G)/r(G) >= (2s-2)/s = 2 - 2/s -> 2.

Since w' is even and less than 2r (Allie's Theorem 1), in fact r = s and w' = 2r-2.

*Numerical check.* `verify.py` computes r and w' exactly without using the recursion: (2,2) for the Petersen graph and
(3,4) for the next graph, of order 32. The run for the third graph (order 98) was stopped before it finished.

## Remaining open and not searched

Both constructions use 2-edge-cuts. The repository lists the cyclically 4-edge-connected version as open.
Zenodo, the Palomar registry and Semantic Scholar could not be opened, and several GitHub keyword queries hit rate limits.

## References

- I. Allie, Weak oddness to resistance ratios in snarks, arXiv:2611.32276.
- A. Wadhawan, weak-oddness-sharpness, GitHub repository, 2026 (link above).
- M. A. Fiol, G. Mazzuoccolo, E. Steffen, Measures of edge-uncolorability of cubic graphs, EJC 25(4) (2018) P4.54
  (cited by both sources; not opened here).
