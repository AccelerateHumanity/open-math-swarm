# Weighted Turan densities of K_4^3: the 4k+3 part of Conjecture 1 fails for every k >= 1

**Status: written argument, NOT refereed and NOT checked in Lean.** The session was stopped on request before those steps.

**Statement.** arXiv:2610.39085, Conjecture 1: for every k >= 0, pi_N(K_4^3,4k+1) = pi_N(K_4^3,4k+2) = k, pi_N(K_4^3,4k+3) = k + pi(K_4^{3-}), pi_N(K_4^3,4k+4) = k + pi(K_4^3).
Here pi_N(K_4^3,t) is the limit of the maximum total weight / C(n,3) over weights w: C([n],3) -> N such that every 4-set of
vertices has total weight < t.

**Construction (k >= 1).** Split the vertices into A (fraction a) and B. Triples inside B get weight k-1, triples with one vertex
in A and two in B get k+1, triples with two in A and one in B get k; fill A recursively in the same way. All weights lie in [k-1, k+1].

**Every 4-set has weight <= 4k+2:** BBBB 4(k-1); ABBB 3(k+1)+(k-1) = 4k+2; AABB 2k+2(k+1) = 4k+2;
AAAB 3k + (at most k+1) = 4k+1; AAAA by recursion.

**Density.** Write the density as k+h. Then h(1-a^3) = 3a(1-a)^2 - (1-a)^3, so h(a) = (1-a)(4a-1)/(1+a+a^2). At
a = (sqrt 7 - 1)/3 this is 2 sqrt 7 - 5 = 0.29150... Hence pi_N(K_4^3,4k+3) >= k + 0.2915, while the published flag algebra
upper bound for pi(K_4^{3-}) is about 0.2871. So the conjectured value k + pi(K_4^{3-}) is too small for every k >= 1.

**Checked again independently:** all 4-set types to recursion depth 5 for k = 1..5, and the value of h.

**Not settled:** k = 0 (true by definition for t = 3) and the parts 4k+1, 4k+2, 4k+4; a matching upper bound for 4k+3.

**Prior art:** a GitHub lookup of the paper's number on 25 December 2026 found nothing. Zenodo, Palomar and Semantic Scholar were blocked.
The upper bound 0.2871 is quoted from memory of the literature and must be given its exact reference before publication.
