# Entropy proof that the minimum of rho over D(H23) is rho(H23), with a stability estimate

**Source.** S. Hoory, *On the Girth of Graph Lifts*, arXiv:2401.01238v3, Section 6, Conjecture 2: "The minimal possible
rho for a graph in D(H23) is rho(H23)." Also asked in arXiv:2410.10337v4, Section 6, item 3.

**Verdict.** The conjecture is true. Route A of this project had its Lean proof accepted (id
`own_arXiv_2401_01238_Section_6_Conjecture_b8f6ee23`) before this one, by a different and shorter argument (a test vector
for I - uA + u^2(D-I)); route C also has an accepted file. This is therefore a **duplicate** as far as settling the
statement goes. It was found independently, is itself accepted in Lean (`solution.lean`, id
`own_arXiv_2401_01238_Section_6_Conjecture_723ac21c`, axioms propext, Classical.choice, Quot.sound), and gives one thing
more: the stability estimate at the end (not formalized).

## Statement

Graphs are finite; multiple edges, whole-loops and half-loops are allowed; a half-loop is one directed edge e = e^-1.
D(H23): connected graphs with half of the vertices of degree 2 and half of degree 3. B(f,e) = 1 if head(f) = tail(e) and
e != f^-1, else 0. rho(G) is the spectral radius of B (= growth rate of the universal cover, Corollary 2.5 of the paper).

**Theorem.** rho(G) >= rho(H23) = rho0 for G in D(H23), where rho0 = 1.52137... is the real root of x^3 = x + 2.

## Proof

**1. Sub-eigenvector.** Suppose rho(G) < s < rho0. By Gelfand's formula ||B^k|| <= s^k for some k >= 1 (row-sum norm), and
x = sum_{m<k} s^-m B^m 1 satisfies x >= 1 and Bx <= s x. For a directed edge d with tail v this says
  sum over e != d with tail(e) = v of x_e <= s x_{d^-1}.   (1)

**2. Classes.** Give a directed edge e the class
- 1 if both ends have degree 3;
- 2 if one end has degree 2 and both neighbours of that end have degree 3;
- 3 otherwise.

So the class is min(3, length) of the path through degree 2 vertices containing e. It is invariant under inversion, and the
two directed edges leaving a degree 2 vertex have the same class. Weights:
  p(1) = a = 4/rho0^3 = 1.1359..., p(2) = 1, p(3) = 3/4.
Any three of them satisfy strict triangle inequalities.

**3. Entropy at a vertex.** At a degree 3 vertex with outgoing edges 1,2,3 of weights p1,p2,p3 put w_ij = (p_i+p_j-p_k)/2 > 0,
so p_i = w_ij + w_ik. Write f(t) = t log t and h = sum f(p_i) - 2 sum f(w_ij). The log-sum inequality applied to (1) for each
i, with multipliers w_ij, and summed over i gives (e_i the outgoing edges)
  h <= sum_i p_i ( log x(e_i^-1) - log x(e_i) + log s ).   (2)
At a degree 2 vertex (1) gives (2) with h = 0.

**4. Discharging.** Let L = log rho0 and K = (13/10) log 2. Each directed edge from a degree 3 vertex to a degree 2 vertex
gets the charge q(2) = K/2 - L > 0 or q(3) = K - (3/2)L > 0 according to its class (class 1: q(1) = 0).
- Degree 2 vertex u, class 2: K - 2L = 2 q(2), exactly the charge on the two edges coming in from its neighbours.
- Degree 2 vertex u, class 3: at most one neighbour has degree 3, and K - 2(3/4)L = q(3) covers that charge.
- Degree 3 vertex of type (i,j,k): S(i,j,k) := h - L(p_i+p_j+p_k) - K + q(i)+q(j)+q(k) >= 0, by the finite table

| type | S | type | S |
|---|---|---|---|
| 111 | 0.03103 | 133 | 0.15481 |
| 112 | 0.00848 | 222 | 0.01228 |
| 113 | 0.06338 | 223 | 0.12147 |
| 122 | 0 exactly | 233 | 0.27204 |
| 123 | 0.07433 | 333 | 0.52935 |

The zero is exact. For type (1,2,2), w = a/2, a/2, 1 - a/2, and 1 - a/2 = rho0^-2 because rho0^3 = rho0 + 2; with
log a = 2 log 2 - 3L this gives h = (a+4)L, which equals L(a+2) + K - 2q(2). The other nine inequalities are proved in Lean
from rational bounds (powers of 2 against powers of rationals), not in floating point.

**5. Sum.** Add (2) over all vertices, using step 4. The terms p(e)(log x(e^-1) - log x(e)) cancel under e <-> e^-1, the
charges cancel, and +K at degree 3 vertices cancels -K at degree 2 vertices since there are equally many. What remains is
  (log s - log rho0) * sum_e p(e) >= sum over degree 3 vertices of S(type) >= 0.   (3)
As sum_e p(e) > 0 this contradicts s < rho0. So rho(G) >= rho0.

**6. H23.** x = rho0^2 on the edges from degree 2 to degree 3, rho0 on their inverses, 2 on the half-loop satisfies
Bx = rho0 x, so rho(H23) <= rho0 (compare |v|/x for an eigenvector v); with step 5, rho(H23) = rho0. QED

## Stability (not in the Lean file)

G is connected with minimum degree 2 and maximum degree 3, so B is irreducible (Proposition 2.1 of the paper) and has a
positive Perron vector x with Bx = rho(G) x. Steps 2 to 5 hold for it with s = rho(G). Let beta be the fraction of the
degree 3 vertices that are not of type (1,2,2). There are 5n directed edges for n vertices of degree 3, and p <= a < 1.136,
so (3) gives

  **log(rho(G)/rho0) >= 0.0084 beta / 5.68 > 0.0014 beta.**

So near-minimizers must look locally like H23 at most degree 3 vertices, and rho(G) = rho0 forces beta = 0. The constant is
not optimized. (Route A characterizes equality exactly: G is a lift of H23.)

## Checks

`check.py` recomputes the table and tests (3), with sum p replaced by the upper bound 5.7n, on 2788 random connected
multigraphs with up to 9 + 9 vertices, including half-loops and loops: no violation. It is not part of the proof.

## Scope and uncertainty

- Lean defines rho as the spectral radius of B; its equality with the growth rate of the universal cover is cited.
- The stability estimate is proved above by hand and tested numerically only.
- Prior art: web searches (extracts only) and the reachable trackers show no earlier solution. GitHub issue search was
  mostly rate limited; Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## References

1. S. Hoory, arXiv:2401.01238.
2. I. Eisner, S. Hoory, arXiv:2410.10337.
