# Conjecture 3 of "Extremal Betti Numbers and Persistence in Flag Complexes" is false

**Source.** L. Beers, M. B. Botnan, *Extremal Betti Numbers and Persistence in Flag Complexes*,
arXiv:2502.21294v1 (SoCG 2025), Section "Discussion", Conjecture 3.

**Statement (as printed).** Let G(n,m) denote the collection of graphs on n vertices and m edges. If
G is in G(n,m) and b1(G) = max over H in G(n,m) of b1(H), then G contains a complete bipartite spanning
subgraph.

Here b1(G) = dim H_1(X(G); k), X(G) is the flag (clique) complex, and k is "a fixed, but arbitrary,
field". The two classes of the bipartite graph are nonempty (otherwise the conclusion is empty), so
the conclusion says that the complement of G is disconnected. Call such a G *split*.

**Verdict.** False, over every field, for every n >= 7 with m = C(n,2) - n. Lean-checked:
`solution.lean`, id `own_arXiv_2502_21294_Conjecture_3_e414f8ad`.

The statement as printed has no lower bound on m, and it also fails for cheap reasons when m is small
(n=5, m=4: the 4-cycle plus an isolated vertex is the only maximiser). The authors' Figure 10 only
looks at m >= n^2/4, so the counterexamples below are in that range: C(n,2) - n >= n^2/4 for n >= 6.

## The counterexample

For n >= 7 let D be the graph on 0,...,n-1 with the n edges

    01, 02, 12 (a triangle);  3j for 4 <= j <= n-1 (a star);  04,

and let G be its complement. G has C(n,2) - n edges. D is connected, so G is not split.

**Theorem.** For n >= 7, m = C(n,2) - n and any field k, some maximiser of b1 on G(n,m) is not split.

It suffices to prove (1) b1(G) >= 2 and (2) every split H in G(n,m) has b1(H) <= 2. Indeed, let M be a
maximiser. If M is not split we are done. If M is split, then b1(M) <= 2 <= b1(G), so G is a maximiser,
and G is not split.

**(1) b1(G) >= 2.** In G the neighbours of 3 are exactly 0, 1, 2, and these are pairwise non-adjacent.
So the edges 13 and 23 lie in no triangle, and the coefficients of [13] and [23] vanish on every
boundary of a 2-chain. They define a linear map H_1 -> k^2. The 4-cycles i-3-0-5-i for i = 1, 2 exist
in G (0, 1, 2 are all adjacent to 3 and to 5) and are sent to the two unit vectors.

**(2) The bound for split graphs.** Let V = A ∪ B with all A-B edges in H, and let c_A, c_B be the
numbers of components of H[A], H[B]. Then b1(H) <= (c_A - 1)(c_B - 1) (equality is Proposition 5 of the
paper; only this inequality is needed). Direct proof: fix a0 in A, b0 in B, and write [uv] for the
class of an oriented edge modulo boundaries. Then [uv] + [vw] = [uw] for every triangle. Put

    psi(a,b) = [ab] - [a0 b] + [a0 b0] + [b0 a].

Let t(a) = [a0 b0] + [b0 a] for a in A and t(b) = [a0 b] for b in B. For an edge uv the class
[uv] - t(v) + t(u) is psi(u,v) if u in A, v in B; it is -psi(v,u) if u in B, v in A; and it is 0 if u, v
are in the same part, by the triangles with b0 or a0. Summing over a cycle, the t-terms cancel, so
H_1 is spanned by the psi(a,b). If a, a' in A are adjacent, the triangles a a' b and b0 a a' give
psi(a,b) = psi(a',b); the same holds in B. So psi depends only on the components of a and b.
Finally psi(a0,b) = 0 and psi(a,b0) = 0. This leaves (c_A - 1)(c_B - 1) generators.

Put p = |A|, q = |B|, x = c_A - 1, y = c_B - 1, so p >= x+1, q >= y+1, p+q = n. Choose a set R of one
vertex from each component of H[A]. Every v in A has at least x non-neighbours in R other than itself.
Hence, counting pairs in two ways, the sum over r in R of the number of non-neighbours of r in A is at
least px, and each of the p-x-1 vertices of A \ R has at least x non-neighbours in A. So the sum of
non-degrees inside A is at least 2px - x(x+1). The same holds for B. H has exactly n missing edges, so

    2px - x(x+1) + 2qy - y(y+1) <= 2n.                                   (*)

Suppose xy >= 3. For fixed p the function 2px - x(x+1) is nondecreasing in integers x <= p-1.
- If x, y >= 2, the left side of (*) is at least (4p-6) + (4q-6) = 4n - 12 > 2n, as n >= 7.
- If x = 1, then y >= 3 and q >= 4, and the left side is at least (2p-2) + (6q-12) = 2n + 4q - 14 > 2n.
- y = 1 is symmetric.

Each case contradicts (*), so b1(H) <= xy <= 2.  QED

The smallest case is n = 7, m = 14. For n = 6, m = 9 the argument fails and so does the example:
K_{3,3} has b1 = 4.

## Computer checks

`enumerate_small.py n` (needs `geng` from nauty) goes through all graphs on n vertices up to
isomorphism and computes b1 over F_2. Run for 5 <= n <= 9. For m >= floor(n^2/4) with positive
maximum, the pairs (n,m) with a non-split maximiser are

| (n,m) | max b1 | maximisers | non-split |
|---|---|---|---|
| (7,14) | 2 | 4 | 1 |
| (8,20) | 2 | 3 | 1 |
| (9,22) | 6 | 4 | 1 |
| (9,25) | 3 | 2 | 1 |
| (9,27) | 2 | 3 | 1 |

(7,14), (8,20), (9,27) are the family above. In each case some other maximiser is split. When the
maximum is 0 every graph with m edges is a maximiser; those m are not in the table. For n = 7,...,12
the rational b1 of the example was also computed directly, and equals 2.

## What remains open

The weaker statement "for m >= floor(n^2/4), *some* maximiser contains a complete bipartite spanning
subgraph" is not refuted here. It held for all 5 <= n <= 9 where the maximum is positive. It is not
proved. It would mean that the solid curves in the authors' Figure 10 are the true maxima.

## Lean

`solution.lean` defines the flag complex as a Mathlib `AbstractSimplicialComplex`, its simplicial chain
groups and boundary maps over a field, and b1 as dim(ker/im). `Statement` says that the conjecture
holds over at least one field, with no restriction on n and m; `solution : ¬ Statement` therefore
refutes it over every field. `fails_for_all_n_ge_seven` is the theorem above, including
floor(n^2/4) <= m. The checker reports only the axioms propext, Classical.choice, Quot.sound.

## Prior art

The tracker lookup found one hit, Open Math Agents pull request 73930, and review issue 162624 about
it, whose title says its main result is the paper's Theorem 10, not this conjecture; neither was opened
here. Web searches by content, title and authors found only the paper. GitHub search was partly
rate-limited. Zenodo, Palomar and Semantic Scholar could not be reached.

## References

- L. Beers, M. B. Botnan, arXiv:2502.21294.
- M. Adamaszek, *Extremal problems related to Betti numbers of flag complexes*, Discrete Appl. Math.
  173 (2014) 8-15 (cited by the paper; not read here).
