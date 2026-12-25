# Conjecture 6.8 of arXiv:2306.15702 is false

**Source.** Linus Tang, *Extremal Bounds on Peripherality Measures*, arXiv:2306.15702 (Discrete Math. Lett. 12 (2023) 201-208), Conjecture 6.8.

**Definitions (proof of the theorem preceding Claim 6.7).** Graphs are finite, simple, undirected. For an integer `a`, `n_a(u,v)` is the number of vertices `x` with `d(x,u) < a + d(x,v)`, and `N_a(u,v) = n_a(u,v) - n_a(v,u)`. `G` is *NT-balanced* if `N_0(u,v)=0` for all `u,v` (equivalently, Trinajstić index 0), and *ultra NT-balanced* if `N_a(u,v)=0` for all integers `a` and all `u,v`.

**Conjecture 6.8.** Every NT-balanced graph is also ultra NT-balanced.

The paper does not write "connected"; distances require it. The counterexample is connected, so this makes no difference.

**Verdict: false.** The proof is accepted by Lean (`solution.lean`, `theorem solution : ¬ Statement`).

## The counterexample

Let `G` be the Cayley graph of `S_3 x Z_4` with connection set
`{(r,0), (r^-1,0), (s,1), (s,3), (t,2)}`, where `r` is a 3-cycle and `s != t` are transpositions
(`g` is joined to `g*c`). It has 24 vertices, is 5-regular, connected, and has diameter 4.

For a pair `u,v` let `h(k)` be the number of `x` with `d(x,u)-d(x,v)=k`. Then `N_0(u,v)=0` says
`sum_{k<0} h(k) = sum_{k>0} h(k)`, while all `N_a(u,v)=0` says `h(k)=h(-k)` for every `k`.

* `N_0(u,v)=0` for all pairs (finite check, `verify.py`, and in Lean).
* For `u = (id,0)` and `v = (r,2)` (`r` given by `0->1->2->0`, `s` fixing 0, `t` fixing 2) the values are

| k | -3 | -2 | -1 | 0 | 1 | 2 | 3 |
|---|---|---|---|---|---|---|---|
| h(k) | 2 | 1 | 7 | 4 | 6 | 3 | 1 |

Both sides sum to 10, so `N_0=0`, but `n_{-2}(u,v) = h(-3) = 2` and `n_{-2}(v,u) = h(3) = 1`, so `N_{-2}(u,v)=1`.
Likewise `n_2(u,v)=20`, `n_2(v,u)=21`. Hence `G` is NT-balanced and not ultra NT-balanced. QED

`verify.py` is plain Python without libraries; it prints the edge list as well.
The Lean file proves that its distance table is the graph distance: the table is 0 on the diagonal, changes by at most 1 along an edge,
and every positive entry has a neighbour with an entry smaller by 1. It then checks the counts by `decide +kernel`.

## Infinitely many counterexamples

Replace every vertex of `G` by an `m`-clique, joining cliques completely when the vertices were adjacent.
Distances between different fibres are those of `G`; inside a fibre they are 0 or 1. Two vertices of one fibre are exchanged by an automorphism, so their distribution is symmetric.
For vertices over `u != v`, the fibres of `u` and `v` contribute `-d, 1-d (m-1 times)` and `d, d-1 (m-1 times)` with `d=d(u,v)`,
which cancel; every other vertex of `G` contributes `m` times. In `G` too, `x=u` and `x=v` cancel each other. So for all `k`,
`h'(k)-h'(-k) = m (h(k)-h(-k))`. The blow-up, with `24m` vertices, is therefore NT-balanced and not ultra NT-balanced. (Checked numerically for m=2,3.)

## Why small examples mislead

**Lemma.** (i) An NT-balanced graph of diameter at most 2 is ultra NT-balanced. (ii) So is one of diameter at most 3 in which all vertices have the same distance sum (for example, a vertex-transitive one).

*Proof.* Put `e_k = h(k)-h(-k)` for a pair `u != v`, and let `D` be the diameter. If `d(x,u)-d(x,v)=D` then `d(x,v)=0`, so `x=v` and `d(u,v)=D`; symmetrically for `-D`. So `e_D=0`.
NT-balance gives `e_1+...+e_D=0`. For `D<=2` this gives `e_1=0`. For `D=3` it gives `e_1+e_2=0`, and equal distance sums give `e_1+2e_2=0`, so both vanish. QED

Cayley graphs of abelian groups are always ultra NT-balanced: `x -> u+v-x` is an automorphism exchanging `u` and `v`.

## Computations (not part of the Lean proof)

* All connected graphs with 3 to 10 vertices and minimum degree at least 2 (`nauty-geng`, `small.cpp`): no counterexample. A leaf `v` with neighbour `w` has `n_0(v,w)=1`, `n_0(w,v)=n-1`, so for `n>=3` a graph with a leaf is not NT-balanced. Hence a counterexample has at least 11 vertices.
* All connected Cayley graphs of nonabelian groups of order at most 22 (`cayley.py`; the number of groups found agrees with the known counts, and order 23 has only the abelian group): no counterexample. So 24 is the least order of a counterexample among Cayley graphs.
* Order 24, valency at most 5: counterexamples occur on five of the twelve nonabelian groups, the smallest valency found being 4.
* Random graphs with a semiregular group of automorphisms on up to 22 vertices (`orbit.cpp`): no counterexample.

## What remains uncertain

The disproof itself is complete. The least order of a counterexample over all graphs is open here (between 11 and 24).

Prior art: our tracker lookup and web searches found no earlier resolution. GitHub issue searches were partly rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be opened.
MathWorld's page on the Trinajstić index, the Filomat 2024 paper *Two Conjectures on Trinajstić Index* and arXiv:2612.29822 (index of trees) were seen only as search extracts, which concern other conjectures.

## References

* L. Tang, arXiv:2306.15702.
