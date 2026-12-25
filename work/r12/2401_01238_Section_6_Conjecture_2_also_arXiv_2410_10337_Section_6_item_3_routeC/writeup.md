# The minimal growth rate in D(H23) is rho(H23)

**Source.** S. Hoory, *On the Girth of Graph Lifts*, arXiv:2401.01238 (v3), Section 6, Conjecture 2: "The minimal possible rho for a graph in D(H23) is rho(H23)." Also I. Eisner, S. Hoory, *Entropy and the growth rate of universal covering trees*, arXiv:2410.10337 (v4), final list, item 3 (there with K_4 minus an edge, a 2-lift of H23, which has the same rho).

**Verdict.** True. Complete proof below; formalized in `solution.lean` (checker: PASS, id `own_arXiv_2401_01238_Section_6_Conjecture_710af7c1`, axioms propext, Classical.choice, Quot.sound).

**Status within this project.** Duplicate: the route A agent had a different proof (quadratic form I - uA + u^2(D - I)) accepted in Lean about a minute earlier, id `own_arXiv_2401_01238_Section_6_Conjecture_b8f6ee23`. The proof below was found independently.

**Statement.** Let G be a finite connected graph (multi-edges, whole-loops and half-loops allowed) with half of its vertices of degree 2 and half of degree 3. Let rho(G) be the spectral radius of its non-backtracking matrix B. Then rho(G) >= p, where p = 1.52137... is the real root of p^3 = p + 2, and p = rho(H23).

## Proof

**H23.** Indexing directed edges by type, the positive vector (half-loop: 2; edges into the degree-3 vertex: p^2; edges out of it: p) satisfies Bx = px, because p^3 = p + 2. Hence rho(H23) = p. (Only rho(H23) <= p is needed for the inequality.)

**Subinvariant vector.** Suppose rho(G) < r < p. By Gelfand's formula ||B^k||_inf <= r^k for some k >= 1. Put x = sum_{j<k} r^{-j} B^j 1. Then x > 0 and Bx = r(x - 1 + r^{-k}B^k 1) <= rx. Write e' for the inverse of a directed edge e. For edges leaving a vertex v this says: at degree 2 with outgoing edges a, b: x_b <= r x_{a'}, x_a <= r x_{b'}; at degree 3 with outgoing edges a, b, c: x_b + x_c <= r x_{a'}, and cyclically.

**Weights.** Let s = log p, L = log r, A = 4/p^3 = 1.1359.... Give a directed edge weight w = A if both ends have degree 3, and w = 1 otherwise. So w(e) = w(e'). Let c(v) = 1 if deg v = 3, else 0, and lambda = 0.03. Define

F(e) = w(e)(L - s + log x_{e'} - log x_e) - lambda (c(h e) - c(t e)).

**Local claim.** The sum of F over the edges leaving v is at least 2s + 2 lambda if deg v = 3, and at least -(2s + 2 lambda) if deg v = 2.

*Degree 2.* Both weights are 1. The inequalities for x give sum (L + log x_{e'} - log x_e) >= 0, and the lambda terms contribute at least -2 lambda.

*Degree 3.* Let k be the number of outgoing edges whose other end has degree 3. The weights sum to 3 + (A-1)k and the lambda terms to -lambda(k-3), so the claim is

S := sum w(e)(L + log x_{e'} - log x_e) >= s(5 + (A-1)k) + lambda(k - 1).

We use log(y+z) >= q log(y/q) + (1-q) log(z/(1-q)) for 0 < q < 1.

- k = 0. Use q = 1/2 throughout: S >= 3 log 2 >= 5s - 0.03. (Numerically 2.0794 against 2.0681.)
- k = 1. From the heavy edge use 1/2, 1/2. From a light edge use q = A/2 = 2/p^3 for the heavy edge and 1 - q = 1/p^2 for the other light one; these add to 1 since p^3 = p + 2. All log x_e cancel, and S >= A log 2 - 2(A/2)(log 2 - 3s) + 2(1/p^2)(2s) = s(3A + 4/p^2) = s(4 + A), as 2A + 4/p^2 = 4. This is exactly what is required; this is the local type of H23.
- k = 2. From a heavy edge use q = 1/(2A) = p^3/8 for the light one and 1 - q for the other heavy one; from the light edge use 1/2, 1/2. The logs cancel and S >= (3 log 2 - 3s) - (2A-1) log(1 - p^3/8) + log 2 >= s(3 + 2A) + 0.03. (2.2516 against 2.2422.)
- k = 3. Use q = 1/2: S >= 3A log 2 >= s(2 + 3A) + 0.06. (2.3621 against 2.3292.)

**Summation.** There are equally many vertices of degree 2 and 3, so summing over all vertices gives sum_e F(e) >= 0. Since e -> e' is a bijection of the directed edges preserving w and exchanging h and t, the terms with log x and with c cancel, and sum_e F(e) = (L - s) sum_e w(e). As sum_e w(e) > 0, L >= s, i.e. r >= p. This contradicts r < p. QED

Connectedness is not used beyond V being nonempty.

**How it was found.** By the variational principle, log rho is the maximum of entropy per step over stationary processes on directed edges. The weights w and the splitting probabilities describe a reversible test process, and lambda is a Lagrange multiplier for the degree constraint. Any lambda from about 0.019 to 0.0397 works.

## Checks and limits

- The Lean theorem states that rho(H23) is the least element of {rho(G) : G in D(H23)}, with rho defined as the spectral radius over the complex numbers of the non-backtracking matrix. That this equals the growth rate of balls of the universal cover is Corollary 2.5 of the paper and is not re-proved in Lean.
- The argument does not address which other graphs attain the minimum, nor Conjecture 1 of the paper on n(D(H23), g).
- Prior art: no earlier solution was found by our tracker/GitHub lookup and several web searches (extracts only). Some GitHub queries hit a rate limit; Zenodo, the Palomar registry and Semantic Scholar could not be reached.
- `check.py` samples 20000 random graphs (n = 1..5 vertices of each degree, loops, half-loops and disconnected graphs allowed). The smallest rho found was 1.5213797068, equal to p up to rounding.
