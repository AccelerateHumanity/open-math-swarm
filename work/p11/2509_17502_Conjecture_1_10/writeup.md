# Maximum number of induced odd paths at a fixed number of edges

**Source.** Y. Wang, X. Zhao, M. Lu, *Edge version of the inducibility via the entropy method*, arXiv:2509.17502v2, Conjecture 1.10; Electronic J. Combin. 33(2) (2026), P2.17.

**Statement.** `c(G,H)` is the number of induced copies of `H` in `G`, and `rho(H,m) = max{ c(G,H) : |E(G)| = m }`. `P_k` is the path on `k` vertices.
*Conjecture 1.10: for every odd `k >= 5`, `rho(P_k,m) = (1+o(1)) * 4 * (m/(k+1))^((k+1)/2)`.*

**Verdict.** The conjecture is false as stated. More precisely:

- **Theorem A.** For every odd `k >= 7` it fails: `liminf rho(P_k,m) / (4 (m/(k+1))^((k+1)/2))` is at least `(k+1)/8 > 1` for `k >= 9`, and at least `1.024` for `k = 7`.
- **Theorem B.** For `k = 5` it is true: `rho(P_5,m) = (1+o(1)) m^3/54`.

The failure for `k = 9` (hence the negation of the conjecture) is proved in Lean 4 in `solution.lean`. The case `k = 7` and Theorem B are proved below by hand and are not formalized.

## Theorem A

All graphs here consist of a set of *hubs*, pairwise non-adjacent, and *classes* of `t` further vertices, pairwise non-adjacent. All vertices of a class have the same set of hubs as neighbourhood.

**k >= 9.** Put `l = (k+1)/2`. Take hubs `h_i` and classes `A_i` (`i` in `Z/l`), with `h_i` joined to all of `A_i` and `A_{i+1}`. This is `C_{k+1}` with every second vertex blown up. It has `m = 2lt = (k+1)t` edges. Delete one hub `h_r` and choose one vertex in each class. The chosen vertices and the `l-1` other hubs induce the cycle `C_{k+1}` minus a vertex, that is `P_k`. The vertex set determines `r` and the choices, so there are at least `l t^l = ((k+1)/2) (m/(k+1))^((k+1)/2)` induced copies. This is `(k+1)/8` times the conjectured value, and `(k+1)/8 >= 5/4` for `k >= 9`.

**k = 7.** The construction above only ties with the conjecture. Take instead four hubs `a, b, c, d` and six classes of size `t` with neighbourhoods

`{a}, {b}, {a,c}, {c,b}, {a,d}, {d,b}`.

There are `m = (1+1+2+2+2+2)t = 10t` edges. An induced `P_7` of the form class-hub-class-hub-class-hub-class through the hubs `x, y, z` in this order needs a vertex adjacent to `x` only (among `x,y,z`), one adjacent to `x,y` and not `z`, one adjacent to `y,z` and not `x`, and one adjacent to `z` only. Any such four vertices give an induced path. The number of choices is:

| hubs in order | end at first hub | end at last hub | copies |
|---|---|---|---|
| a, c, b | `{a}` or `{a,d}`: 2t | `{b}` or `{d,b}`: 2t | 4t^4 |
| a, d, b | `{a}` or `{a,c}`: 2t | `{b}` or `{c,b}`: 2t | 4t^4 |
| c, a, d | `{c,b}`: t | `{d,b}`: t | t^4 |
| c, b, d | `{a,c}`: t | `{a,d}`: t | t^4 |

In total there are at least `10 t^4` copies. The conjectured value is `4 (10t/8)^4 = 9.765625 t^4`, so the ratio is at least `1.024`.

**Other values of m.** Take the largest multiple of the period (`k+1` or `10`) not exceeding `m` and add disjoint edges. The number of copies does not decrease, and `m` changes by `O(1)`. So the bounds hold for the lower limit over all `m`.

## Theorem B (k = 5)

*Lower bound* (as in the source). Join a hub `u` to `2t` private vertices, a hub `v` to `2t` private vertices, and both hubs to `t` common vertices. This has `6t` edges and `4t^3` induced `P_5`, which is `m^3/54`. Fill up with disjoint edges for other `m`.

*Upper bound.* Let `G` have `m` edges, let `d_x` be the degrees and `c_{uv}` the number of common neighbours of `u, v`.

1. An induced path `a-u-w-v-b` determines the pair `{u,v}`, a common neighbour `w`, a vertex `a` in `N(u)\N(v)` and a vertex `b` in `N(v)\N(u)`. Hence, summing over unordered pairs,
   `c(G,P_5) <= sum_{u,v} c_{uv} (d_u - c_{uv})(d_v - c_{uv})`.
2. Let `s = sqrt(d_u d_v)` and `c = c_{uv}`, so `c <= min(d_u,d_v) <= s`. By AM-GM `d_u + d_v >= 2s`, so `(d_u-c)(d_v-c) = s^2 - c(d_u+d_v) + c^2 <= (s-c)^2`. Also `c(s-c)^2 <= 4s^3/27` for `0 <= c <= s`. Hence
   `c(G,P_5) <= (4/27) sum_{u,v} (d_u d_v)^(3/2)`.
3. Fix `0 < e < 1` and let `L = {x : d_x >= e m}`. As the degrees sum to `2m`, `|L| <= 2/e`. An edge is counted twice in `sum_{x in L} d_x` only if it lies inside `L`, so `D := sum_{x in L} d_x <= m + |L|^2/2 <= m + 2/e^2`.
4. *Pairs inside L.* From `sqrt(d_u d_v) <= (d_u+d_v)/2`,
   `sum (d_u d_v)^(3/2) <= (1/2) sum_{u in L} d_u^2 (D - d_u) <= (1/2) (D^2/4) sum_{u in L} d_u = D^3/8`.
5. *Other pairs.* One degree is below `e m` and the other is at most `m`, so `sqrt(d_u d_v) <= sqrt(e) m`. The sum of `d_u d_v` over unordered pairs is at most `(2m)^2/2 = 2m^2`. So these pairs contribute at most `2 sqrt(e) m^3`.
6. Altogether `c(G,P_5) <= (m + 2/e^2)^3/54 + (8/27) sqrt(e) m^3`. With `e = m^(-1/3)` this is `(m^3/54)(1 + O(m^(-1/6)))`. QED

## Checks

- `verify.py` counts all induced paths exactly. For `k = 7`, `t = 1..4` it finds 14, 192, 918, 2816, at least `10t^4 =` 10, 160, 810, 2560; the conjectured values are 9.77, 156.25, 791.02, 2500. For `k = 9`, `t = 1..3` it finds 10, 240, 1620, at least `5t^5 =` 5, 160, 1215; the conjectured values are 4, 128, 972. It also checks `k = 11`, and the inequalities of steps 1 and 2 on 3000 random graphs.
- `limit_opt.py` numerically maximizes the limit problem over all hub/class structures with few hubs. The best ratios found are 1 for `k = 5`, 1.024 for `k = 7`, 1.25 for `k = 9` and 1.5 for `k = 11`. This is numerical evidence only, from random starts and at most 5, 6, 6 and 7 hubs respectively.

## Lean

`solution.lean` defines `inducedPaths G k` (number of vertex sets inducing a copy of `pathGraph k`), `rho k m` (supremum over graphs on `Fin n`, all `n`, with exactly `m` edges, proved bounded for `k >= 2`) and `Statement` (asymptotic equivalence for every odd `k >= 5`). It proves `not Statement` by the case `k = 9`. The project's checker accepted it (id `own_arXiv_2509_17502_Conjecture_1_10_a18a55ba`), with only the standard axioms.

## What remains open

- The true constant for odd `k >= 7`. We do not claim that `1.024`, `5/4`, ... are optimal.

## Prior art and limits of the search

- T.-W. Chao, A. Cohen Antonir, A. Li, H.-H. H. Yu, *Edge inducibility via local directed graphs*, arXiv:2509.24064, refutes the companion conjecture for paths with an **even** number of vertices (Conjecture 1.9 of the source). Its remark after Theorem 1.5 covers all even `k >= 4`. It says for general paths that the authors have no good candidate for a conjecture. We found nothing there on Conjecture 1.10.
- Open Math Agents, pull requests 78465, 82124 and 166571, state and refute Conjecture 1.8 of the source (cycles). We read the files: they do not concern paths.
- Web searches found no treatment of Conjecture 1.10. The journal version was seen only as a search extract, which still shows the conjecture (as Conjecture 10). Zenodo, the Palomar registry and Semantic Scholar could not be reached, and some GitHub searches were refused by a rate limit.
