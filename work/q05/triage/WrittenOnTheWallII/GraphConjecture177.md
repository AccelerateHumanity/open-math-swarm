# WOWII Conjecture 177: Ls(G) + b(G) >= 2 alpha(G) + sigma(G)

**Target.** `WrittenOnTheWallII.GraphConjecture177.conjecture177`: for a connected graph G on a finite
type with at least two vertices, `2 * G.indepNum + secondSmallestDegree G <= Ls G + b G` (in the reals).
Ls = maximum number of leaves of a spanning tree, b = order of a largest induced bipartite subgraph,
sigma = second entry of the degree sequence in nondecreasing order. The formal statement matches the source.

## Status: true, and already claimed by others before this work

- formal-conjectures PR 11064 ("Prove Written on the Wall II conjecture 177"), opened by others: its commit
  ce6b9278 (author name Dragons382, 21 Dec 2026) contains a Lean proof adding 1083 lines to the problem file; its
  head commit 8eab38a8 (Humza Anwar, 24 Dec 2026) replaces it by a link to PALOMAR-2026-12-24-000154.
- PR 10717 (Samuel De Queiroz, 17 Dec 2026) marks the statement solved and says a Lean 4 proof exists.
- That PR and the problem file mention an earlier candidate proof in the WOWII register (Riku Sakaguchi,
  20 Nov 2026), unreviewed.

We read the PR commits and the first part of the Lean code by git; we did not build that code, and could not
open the Palomar entry, the register, or the PR discussion pages. No priority is claimed here.
The proof below was found before we read any of that code, does not use it, and is accepted by our Lean checker.

## Proof

Let s0 = sigma(G) >= 1. At most one vertex v0 has degree < s0. Let A be a maximum independent set, C = V \ A.

If |A| = 1, G is complete and Ls + b >= (n-1) + 2 >= 2 + sigma. Let |A| >= 2.

**Reduction.** A connected dominating set D gives a spanning tree with at least n - |D| leaves, and an
independent T in C gives b >= |A| + |T|. So it suffices to find such D, T with
|D| + |A| + s0 <= n + |T|.

**End pieces.** Let H be connected with a cut vertex. Then there are a cut vertex z and a nonempty Q in
V(H) \ {z}, with v0 not in Q, such that all H-neighbours of Q lie in Q + z and no vertex of Q is a cut vertex of H.
(Take (z,Q) with this neighbourhood property and |Q| minimum. If y in Q is a cut vertex, a part Y of H - y that
misses z is contained in Q - y, contradicting minimality.)

**Step 1: there is R in C with |R| = s0 - 1 and G - R connected.** Add vertices one at a time. If |R| = j < s0 - 1
and no vertex of C \ R can be added, every vertex of C \ R (nonempty by degrees) is a cut vertex of G - R. Take an end piece (z,Q):
Q contains no cut vertex, so Q is in A, so a in Q has all its neighbours in R + z and
deg a <= j + 1 < s0, while a != v0. Contradiction.

Call such R valid. Put M = C \ R, nonempty since a vertex of A other than v0 has s0 > |R| neighbours in C.
As G - R is connected and A is independent, every vertex of A has a neighbour in M.
Choose R valid with the number k of components of G[M] maximum. Let H = G - R.

Fact (*): if D contains M, D is in V(H), and G[D] has r components, then adding at most r - 1 vertices of A makes it
connected (H is connected and V(H) \ M = A is independent, so some new vertex of A always meets two components).

**Step 2: every vertex of R has a neighbour in M.** Take D = M plus at most k-1 connectors, and T one vertex
from each component of G[M]. Then |D| <= |M| + k - 1 and |M| + (s0 - 1) + |A| = n give the bound.

**Step 3: some w in R has no neighbour in M.** Now T = {w} + one vertex per component is independent, |T| = k+1,
so |D| <= |M| + k suffices.

*Claim: some a in A, a != v0, has all its neighbours in M in different components of G[M].* Suppose not.
(X) A vertex x of a component K of G[M] with |K| >= 2 is a cut vertex of H. Otherwise R' = R - w + x is valid
(w has a neighbour in A by maximality of A), and the new M' = M - x + w has at least k + 1 components: w is isolated in it,
and K - x is nonempty. This contradicts the choice of R.
A vertex of A other than v0 exists and has two neighbours in one component, so H has a cut vertex.
Take an end piece (z,Q). If y in Q were in A, then y has two distinct neighbours p, q in one component of G[M]; by (X) both are
cut vertices, so neither is in Q, so p = q = z, a contradiction. So Q is in M. Take x in Q; it is not a cut vertex, so by (X)
it is isolated in G[M]. A neighbour of x in Q would lie in M, so x has none, and all neighbours of x lie in R + z.
Since w is not adjacent to x, deg x <= |R| - 1 + 1 = s0 - 1, while x != v0. Contradiction.

*Construction.* Take a from the claim, m = |N(a) in M|, U = R \ N(a). From deg a >= s0 = |R| + 1 we get m >= |U| + 1.
M + a has k - m + 1 components; by (*) add at most k - m vertices of A to make it connected. For each u in U add a
neighbour of u in A. The result D is connected (each vertex of A meets M) and dominating (R \ U is
dominated by a), and |D| <= |M| + 1 + (k - m) + (m - 1) = |M| + k. QED

## How it was checked

Lean: `theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture177.conjecture177` printed PASS, id
`WrittenOnTheWallII_GraphConjecture177_11b091c7`, axioms propext, Classical.choice, Quot.sound only.
In Lean, "number of components of M" is the maximum number of values of a function constant along edges of G[M].

## Uncertain

Nothing known about the truth of the formal statement. Uncertain only: the correctness of the others' proofs (not built or
reviewed by us), and whose proof came first.
