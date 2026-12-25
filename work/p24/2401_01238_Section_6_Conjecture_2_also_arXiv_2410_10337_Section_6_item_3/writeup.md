# The minimal growth rate in D(H23) is rho(H23)

**Source.** S. Hoory, *On the Girth of Graph Lifts*, arXiv:2401.01238v3, Section 6, Conjecture 2: "The minimal possible rho for a graph in D(H23) is rho(H23)." Also I. Eisner and S. Hoory, *Entropy and the growth rate of universal covering trees*, arXiv:2410.10337v4, Section 6, item 3 (with K_4 minus an edge, a 2-lift of H23, so the same rho).

**Verdict.** The conjecture is true. The proof is complete and is formalized in `solution.lean`. The two remarks at the end (equality case; Conjecture 1 of the same section) are proved here by hand and are not in the Lean file.

## Statement

Graphs are finite, given by a vertex set, a set of directed edges ("darts") with tail t(e), and an involution e -> e^{-1}; h(e) = t(e^{-1}). Multi-edges, whole-loops and half-loops (e = e^{-1}) are allowed; deg v is the number of darts with tail v. B is the matrix on darts with B_{f,e} = 1 iff h(f) = t(e) and e != f^{-1}; rho(G) is its spectral radius. H23 has a degree-2 vertex joined by two edges to a degree-3 vertex carrying a half-loop. D(H23) is the set of finite connected graphs with half the vertices of degree 2 and half of degree 3.

**Theorem.** rho(G) >= rho(H23) = r for every G in D(H23), where r = 1.52137... is the real root of r^3 = r + 2.

## Proof

Write L = log r = 0.41962..., alpha = 4/r^3 = 1.13592..., c = 5L - 3 log 2 = 0.018647... .

**Value for H23.** Give the darts from the degree-2 vertex u-value r^2, those from the degree-3 to the degree-2 vertex r, and the half-loop 2. Then Bu = ru (the equations are r + 2 = r^3, r^2 = r*r, and 2r = r*2), u > 0, so rho(H23) = r.

**Weights and flow.** Put w(e) = alpha if both ends of e have degree 3, and w(e) = 1 otherwise; w(e) = w(e^{-1}). Let S(v) be the sum of w over the darts leaving v. For distinct darts a, e leaving v put

    q(a,e) = w(a) + w(e) - S(v)/2.

It is symmetric. If deg v = 2, both weights are 1 and q = 1. If deg v = 3 with weights p, p', p'', then q = (p + p' - p'')/2 > 0, since 1 <= weights <= alpha < 2. In both cases sum_{e != a} q(a,e) = w(a). Hence Q(f,e) = q(f^{-1}, e), for h(f) = t(e), e != f^{-1}, has row sums w(f) and column sums w(e).

**Growth.** Let x_k(f) be the number of non-backtracking walks making k steps from f, so x_0 = 1 and x_{k+1} = B x_k; all are positive. Concavity of log gives

    w(f) log x_{k+1}(f) >= sum_e Q(f,e) [ log x_k(e) + log( w(f)/Q(f,e) ) ].

Sum over f and use the column sums. With E = sum_{f,e} Q(f,e) log(w(f)/Q(f,e)) and W = sum_f w(f),

    sum_f w(f) log x_k(f) >= k E.                                  (1)

If E >= L W, then for every k some f has x_k(f) >= r^k. (2)

So the maximal row sum of B^k is at least r^k for every k, and rho(B) >= r by Gelfand's formula.

**E >= L W.** Group E by vertices: E = sum_v T(v), with T(v) the sum over ordered pairs of distinct darts a, e leaving v of q(a,e) log(w(a)/q(a,e)). If deg v = 2, T(v) = 0 and S(v) = 2. If deg v = 3, let j be the number of darts leaving v whose head has degree 3.

*Claim.* T(v) - L S(v) >= 2L + c(j - 1) at every vertex of degree 3.

- j = 0: T = 3 log 2, S = 3; equality by the definition of c.
- j = 1: weights (alpha,1,1). The flows are alpha/2 = 2/r^3 between the alpha-dart and the others, and 1 - alpha/2 = (r^3-2)/r^3 = 1/r^2 between the others. So T = alpha log 2 + alpha(3L - log 2) + (2 - alpha) 2L = L(4 + alpha), and S = alpha + 2; equality.
- j = 2: weights (alpha,alpha,1), S = 2 alpha + 1, T = (2 alpha - 1) log(alpha/(alpha - 1/2)) + log(2 alpha) + log 2. The left side minus 2L is 0.03940... > c. (In Lean: log(alpha/(alpha-1/2)) >= log 2 - 1 + 1/alpha, log alpha = 2 log 2 - 3L, 0 <= c <= 0.0189.)
- j = 3: S = 3 alpha, T = 3 alpha log 2; the left side minus 2L is 0.09288... > 2c.

Let n be the number of vertices of each degree, and m the number of darts from degree 3 to degree 2. By inversion m is the number of darts from degree 2 to degree 3, so m <= 2n. As sum_v j(v) = 3n - m >= n, we get sum_v (j(v) - 1) >= 0. Since c >= 0,

    E - L W >= 2L n + c sum_v (j(v) - 1) - 2L n >= 0.      QED

Connectivity is not used in the lower bound.

## Two consequences (not formalized)

**Equality case.** The claim's slack is strict for j != 1 if c is replaced by c' = 0.03: at j = 0, -0.01864... > -0.03; at j = 2, 0.0394 > 0.03; at j = 3, 0.0928 > 0.06. So if some degree-3 vertex has j != 1, then E > L W, and (1) gives rho(G) >= exp(E/W) > r. If all j = 1, then m = 2n and no two degree-2 vertices are adjacent, so the universal cover of G is that of H23 and rho(G) = r. Thus rho(G) = rho(H23) exactly when G has the same universal cover as H23.

**Conjecture 1 of the same section** (n(D(H23), g) >= rho(H23)^{(1+o(1)) g/2}; also item 4 in Section 6 of 2410.10337). Let G in D(H23) have girth at least g >= 3 and put k = floor((g-1)/2). By (2) some dart f starts at least r^k non-backtracking walks with k steps. Two different ones cannot end at the same vertex: delete the common initial and the common final darts, and join one remainder to the reverse of the other; this is a closed non-backtracking walk of length between 1 and 2k < g. (If one remainder is empty then so is the other, because the lengths are equal, and the walks coincide.) Hence |V(G)| >= r^{floor((g-1)/2)}.

## Checks

`check.py` evaluates the claim numerically and computes rho for random connected graphs in D(H23) with up to 16 vertices; the smallest value found is r.

## Prior art

Lookups by arXiv number and by phrases on GitHub, and several web searches (extracts only), found no earlier solution. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and one GitHub phrase query was refused by a rate limit. Related but different: results on minimal volume entropy of graphs of given cyclomatic number with real edge lengths (seen only as extracts).

## References

1. S. Hoory, On the Girth of Graph Lifts, arXiv:2401.01238.
2. I. Eisner, S. Hoory, Entropy and the growth rate of universal covering trees, arXiv:2410.10337.
3. N. Alon, S. Hoory, N. Linial, The Moore bound for irregular graphs, Graphs Combin. 18 (2002).
