# Conjecture 1.4 of arXiv:2606.31064 (Jia-Fan-Liu): false as printed, for a = b = 1 and n = r+3 or r+5

**Source.** Xu, Wang, Xi, *Spectral extremal problems for fractional ID-[a,b]-factor-critical graphs*,
arXiv:2606.31064, Conjecture 1.4, attributed to Jia, Fan, Liu, Linear Algebra Appl. 732 (2026) 1-17.
We read the arXiv paper; we could not open the LAA paper, so we rely on the restatement.

**Statement.** Let a <= b be positive integers, r >= 1, and G a graph of order n >= a+r+1. If
lambda(G) >= lambda(H), H = I_r v (K_{a-1} v (K_{n-a-r} u K_1)), then G is fractional
ID-[a,b]-factor-critical unless G = H (up to isomorphism).

Here lambda is the largest adjacency eigenvalue; a fractional [a,b]-factor is h: E -> [0,1] with all vertex
sums in [a,b]; G is fractional ID-[a,b]-factor-critical if G-I has a fractional [a,b]-factor for every
independent I with |I| = r. "v" is join, "u" disjoint union, K_0 is empty.

**Verdict.** False as printed. The failures found occur only for a = b = 1, where we determine them completely
(Theorem 2). The question for large n, or for b >= 2, is **not** settled here. The source's Theorem 1.7
(b >= max(a, 2r+2), G connected, n large) is not contradicted.

## 1. Counterexamples for every r (smallest: K_4 - e)

Let a = b = 1, r >= 1, n = r+3 (allowed, since a+r+1 = r+2). Then H = I_r v (K_2 u K_1). Let G = I_r v P_3,
where P_3 is the path on 3 vertices.

* K_2 u K_1 is a spanning subgraph of P_3 with one edge fewer. So H is a proper spanning subgraph of the
  connected graph G, hence lambda(G) > lambda(H), and G is not isomorphic to H.
* I_r is an independent r-set and G - I_r = P_3. In a fractional [1,1]-factor of P_3 both edges have weight 1
  (look at the leaves), so the middle vertex has sum 2 > 1. So G is not fractional ID-[1,1]-factor-critical.

G is connected. For r = 1, G is the diamond K_4 - e, lambda = (1+sqrt 17)/2 = 2.5616, and H is the paw,
lambda = 2.1701. This case is the one formalized in Lean (`solution.lean`).

## 2. The case a = b = 1 completely

**Theorem 2.** For a = b = 1, r >= 1, n >= r+2, the conjecture holds if and only if n is not r+3 or r+5.

*Proof.* Put m = n-r >= 2. For 0 <= s, 2s+1 <= m, let k = m-2s-1 and M_s = K_s v ((s+1)K_1 u K_k). So H = I_r v M_0.

*Reduction.* A fractional [1,1]-factor is a fractional perfect matching; a graph M has one iff M-S has at most
|S| isolated vertices for every S (this is Theorem 1.5 of the paper with a = b = 1). If G is not
critical, some independent r-set I and some S in G-I, |S| = s, leave at least s+1 isolated vertices in G-I-S.
Keep s+1 of them and add all edges not joining two of them or one of them to the remaining k vertices, nor
inside I: G is a spanning subgraph of G_s := I_r v M_s. Conversely each G_s is not critical. G_s is connected, so
lambda(G) < lambda(G_s) unless G = G_s. Hence the conjecture holds for (r,n) iff lambda(G_s) < lambda(H) for
every s >= 1 with 2s+1 <= m. (If lambda(G_s) >= lambda(H), G_s itself is a counterexample: for s >= 1 it is not
isomorphic to H. Indeed H contains K_m, on one vertex of I_r and the K_{m-1}, while a clique of G_s has at most
1+s+max(1,k) vertices, which is less than m = 2s+1+k except when s = 1, k = 0; in that case G_1 has more edges than H.)

*Comparison.* Fix s >= 1; write G = G_s, L = lambda(G), L' = lambda(H), x > 0 and y > 0 their Perron
vectors. Let S, T, R be the parts of M_s of sizes s, s+1, k. Place H on the same vertices, its special vertex w being
one element of T. By symmetry x is constant (x_I, x_S, x_T, x_R) on the parts, and y equals y_I on I, y_w on w, y_c
on the other m-1 vertices of M_0. Going from G to H one adds the edges inside T-w and between T-w and R and
deletes the s edges from w to S. Therefore

(L' - L) x.y = x^T (A_H - A_G) y = s [ (s-2+k) x_T y_c + k x_R y_c - x_S y_w ].      (1)

The eigenvalue equations give

(2) x_S = x_T + (s x_T + k x_R)/(L+1)   [from L x_S = r x_I + (s-1)x_S + (s+1)x_T + k x_R and L x_T = r x_I + s x_S];
(3) if k >= 1, then x_R >= x_T, with equality for k = 1   [L(x_R - x_T) = (k-1) x_R];
(4) y_w = q y_c with q = (L'-m+2)/L', 0 < q < 1   [L' y_w = r y_I = (L' - m + 2) y_c, and m >= 3].

Since y_w < y_c, L' > L follows as soon as

(5) (s-3+k) x_T + k x_R - (s x_T + k x_R)/(L+1) >= 0.

G contains K_{s+1}, so L >= s and s/(L+1) < 1.

* s+k >= 4. As s-3+k >= 1 and L+1 > 1, the left side of (5) is at least x_T (1 - s/(L+1)) + k x_R (1 - 1/(L+1)) > 0.
* (s,k) = (2,1), m = 6. x_R = x_T, and (5) reads 1 - 3/(L+1) >= 0; G contains K_4, so L >= 3.
* (s,k) = (1,2), m = 5. (5) reads 2x_R - (x_T + 2x_R)/(L+1) >= 0; true as x_T <= x_R and L >= 2 (G contains a triangle).
* (s,k) = (3,0), m = 7. By (1), L' > L iff x_T > q x_S, that is q < (L+1)/(L+4), that is 1 - 5/L' < 1 - 3/(L+4),
  that is 5(L+4) > 3L'. If L >= L' this holds, so L' > L, a contradiction. So L' > L.
* (s,k) = (1,1), m = 4. By (1) and (3), L' > L iff x_T > q x_S, with x_S = x_T (L+3)/(L+1) and q = 1 - 2/L'; that
  is, L+3 > L'. If L >= L' this holds, a contradiction as before. So L' > L.
* (s,k) = (1,0), m = 3. The bracket in (1) is -x_T y_c - x_S y_w < 0, so L > L'.
* (s,k) = (2,0), m = 5. The bracket is -x_S y_w < 0, so L > L'.

So a counterexample exists exactly for m = 3 (G_1 = I_r v P_3) and m = 5 (G_2 = I_r v (K_2 v 3K_1)). QED

The second family, n = r+5: H = I_r v (K_4 u K_1), G = I_r v (K_2 v 3K_1), again for every r >= 1.

## 3. Computations

* `scan.py`: any non-critical G is a spanning subgraph of I_r v M with M on n-r vertices without a fractional
  [a,b]-factor. For all graphs M with at most 7 vertices, all a <= b with a <= n-r-1, and
  r in {1,2,3,4,5,6,8,10,15,20,40,100}, the only M (other than that of H) with lambda(I_r v M) >= lambda(H) are
  P_3 and K_2 v 3K_1, both with a = b = 1. So no counterexample with b >= 2 exists in this range (floating
  point eigenvalues, exact factor criterion).
* `check_ab1.py`: Theorem 2 confirmed numerically for n-r <= 60 and r <= 30, r = 50, 100, 1000.

## 4. What remains uncertain or open

* Whether the LAA original has an extra hypothesis (n large, or b >= 2) that the restatement omits.
* The conjecture for b >= 2 and b <= 2r+1, and for small n when b >= 2r+2.
* Prior art: trackers, GitHub and web search show no earlier refutation. Zenodo, the Palomar registry and Semantic
  Scholar could not be searched. Theorem 2 has a complete proof above but only the refutation is checked in Lean.

## References

1. arXiv:2606.31064. 2. Jia, Fan, Liu, Linear Algebra Appl. 732 (2026) 1-17 (not seen).
3. Anstee's criterion, quoted as Theorem 1.5 in [1].
