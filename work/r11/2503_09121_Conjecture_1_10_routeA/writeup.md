# Conjecture 1.10 of arXiv:2503.09121 is false

Source: M. Ouyang, *On restricted sumsets with bounded degree relations*, arXiv:2503.09121v3 (Mathematika 71, 2025), Conjecture 1.10.

**Statement.** Let D >= 1 be an integer, A, B finite nonempty sets of integers, |B| <= |A|, and R a subset of A x B such that every b in B is related to at most D elements of A. Then |A +_R B| >= |A| + |B| - 1 - floor(5D/2), where A +_R B = {a+b : a in A, b in B, (a,b) not in R}.

**Verdict: false**, already for D = 3. The disproof is accepted in Lean (`solution.lean`, id `own_arXiv_2503_09121_Conjecture_1_10_04825629`). Route B independently found a similar 16-element counterexample, and its Lean proof was accepted a few minutes earlier (id `own_arXiv_2503_09121_Conjecture_1_10_88c5a810`).

## The counterexample (D = 3)

- A = {0, 2,...,8, 11,...,16, 18}, B = {0,...,14}, so |A| = |B| = 15.
- S = {0,1,2,3, 9,10, 23,24, 29,30,31,32}, and R = {(a,b) in A x B : a+b in S}.

Every b has degree at most 3 (the degrees for b = 0,...,14 are 3,3,3,3,2,3,...,3). The remaining sums are {4,...,8, 11,...,22, 25,...,28}, which is 21 numbers. The conjecture asks for at least 15+15-1-7 = 22. `verify.py` checks this.

## A family for every D >= 3 except 4 (written proof, not formalized)

**Theorem.** Let D >= 3, q = floor(D/3), r = floor((D+q)/2). For every n >= 2D+4q+2r there are A, B with |A| = |B| = n and R of degree at most D on B with

|A +_R B| <= |A| + |B| - 1 - 2D - r.

Since r > floor(D/2) for D = 3 and all D >= 5, the conjecture fails for all these D and all large n. The loss 2D + r is about 8D/3. For D = 3 it equals 8 = 3D-1, so the bound |A|+|B|-3D of Theorem 1.5(i) is sharp for D = 3.

*Construction.* Put M = n+r+2q-1, O = {1,3,...,2q-1}, choose h with h >= D+3q+r and n+2q-h >= D+3q+r (possible by the bound on n), and let H = [h, h+r-1]. Let

- A = [0,M] minus (O, M-O, H), B = [0,n-1];
- S = [0, D+q-1] u H u (H+n-1) u [M+n-D-q, M+n-1], and R = {(a,b) : a+b in S}.

The removed sets are disjoint, so |A| = M+1-2q-r = n. The four blocks of S are disjoint, so |S| = 2D+2q+2r. As A+B lies in [0, M+n-1], what remains has at most (2n+r+2q-1) - (2D+2q+2r) = 2n-1-2D-r elements.

*Arithmetic facts.* From 3q <= D: r >= 2q, q+r <= D, 2r-q <= D.

*Lemma.* Let P = [0,infinity) minus O and f(x) = |P n [x,x+r-1]|. Then f(x)+f(2q+1-x) <= 2r-q for every integer x.
Proof. Let g = r-f count the points of the window outside P; we need g(x)+g(y) >= q, y = 2q+1-x. By symmetry x <= q. If x <= 0: moving the window left from x to x-1 adds a point outside P and drops one point, so g(x-1) >= g(x), and g(0) = |O| = q because r >= 2q. If 1 <= x <= q: both windows reach at least 2q, so g(x) and g(y) count the odd numbers in [x,2q-1] and [y,2q-1], which are floor(y/2) and floor(x/2). As x+y = 2q+1 is odd, the sum is q.

*Degrees.* For b in B let L, M1, M2, U be the numbers of a in A with a+b in the four blocks, in order.

1. M1 <= f(h-b) since A is in P. Reflecting by a -> M-a, also M2 <= f(2q+1-(h-b)). By the lemma M1+M2 <= 2r-q <= D. This settles all b with L = U = 0.
2. Suppose L > 0. Then k = D+q-b >= 1. As n >= 2(D+q), U = 0. As h-b > 2q+r, the window for M2 lies in the negative integers, so M2 = 0. Since A misses H, M1 <= |(H-b) minus H| = min(b,r). Finally L <= |P n [0,k-1]|. If k >= 2q this is k-q = D-b, and L+M1 <= D-b+min(b,r) <= D. If k < 2q it is ceil(k/2) <= q, and L+M1 <= q+r <= D.
3. The reflection a -> M-a, b -> n-1-b preserves A, B and S, with h replaced by n+2q-h, which satisfies the same condition. So the case U > 0 follows from case 2. QED

`family.py` confirms the degrees and sizes for D = 3,...,24, eight values of n each and every admissible h.

The bound on n is not optimal. The 15-element example has the same shape (D = 3, q = 1, r = 2, n = 15, h = 9), checked directly.

## What remains open

- D = 4: the conjectured bound was neither proved nor refuted here. A few minutes of annealing found loss 10 = floor(5D/2), never 11.
- The best constant: the loss is at most 3D-1 (Theorem 1.5(i)) and can be 2D + floor((D+floor(D/3))/2). No optimality is claimed for D >= 5, nor for the size 15 at D = 3.

## Method and sources

Simulated annealing (`sa.cpp`, `sa2.cpp`) over pairs (A,T), T the surviving sums, with B recovered as the shifts b having at most D elements of A+b outside T. The family was read off from the outputs.

No earlier resolution was found by web search or the project's lookup. The GitHub part of the lookup was largely rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be searched. The one related GitHub item (lefttosolve2/open-math-agents, `ouyang-one-sided-restricted-sumsets-all-primes`) concerns Conjecture 1.13 of the same paper. arXiv:2612.06900 was seen only as a search extract.
