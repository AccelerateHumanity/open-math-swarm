# Question 4.11 of "Structural Characterisations of (n-1,n)-Trees": the answer is no for every n >= 3

**Source.** G. Kottari, N. Sahni, *Structural Characterisations of (n-1,n)-Trees*, arXiv:2508.17854v3 (1 Aug 2026), Question 4.11 (p. 25).

**Statement.** Let K be a pure n-simplicial complex with p vertices. Suppose that for some 1 <= k <= n-1,
alpha_k(K) = (p-n) C(n,k) + C(n,k+1) and alpha_n(K) = p-n, and that K has no (m,n)-circuit sequences for some 0 <= m <= n-1. Does it follow that K is an (n-1,n)-tree?

**Verdict.** No. A counterexample with n=3, k=1, m=2 is given in Section 1 and is checked in Lean (`solution.lean`). More precisely (Sections 2, 3), for fixed n >= 2, 1 <= k <= n-1, 0 <= m <= n-1:

> **Theorem.** The implication "alpha_k(K) = (p-n)C(n,k)+C(n,k+1), alpha_n(K) = p-n, no (m,n)-circuit sequence ==> K is an (n-1,n)-tree" holds for all pure n-simplicial complexes K if and only if k >= m. If k < m there are infinitely many counterexamples.

For n = 2 one always has k = 1 >= m, which agrees with Theorem 4.10 of the paper; for every n >= 3 the pair k=1, m=2 gives a counterexample. The Lean file covers only the example of Section 1, not the Theorem.

**Definitions** (as in the paper). Facet = n-simplex. An (m,n)-circuit sequence is s_1, e_1, s_2, ..., s_r, e_r, s_{r+1}=s_1 with s_1..s_r distinct m-simplices, e_1..e_r distinct facets, s_j != s_{j+1} both faces of e_j. K is an (n-1,n)-tree if its facets can be ordered so that every facet after the first meets the union of the earlier ones in exactly one (n-1)-simplex with all its faces.

Let I_m(K) be the bipartite graph between facets and m-simplices, with containment as adjacency. Circuit sequences are exactly the cycles of I_m(K) (r=1 is impossible because s_1 != s_2). So K has no (m,n)-circuit sequence iff I_m(K) is a forest.

## 1. The example with n = 3, k = 1, m = 2

Vertices x,y,a,b,c,p,q,u,v,w (p here is a vertex). Facets:

    xyap, xybp, xybq, xyqc, xabc, yabc, xuvw.

There are 10 vertices and 7 = 10-3 facets.

*Edges.* There are 24 = 7*3+3 = 7*C(3,1)+C(3,2): xy; xa,xb,xc,xp,xq; ya,yb,yc,yp,yq; ab,ac,bc; ap,bp,bq,cq; xu,xv,xw,uv,uw,vw. (1+5+5+3+4+6 = 24.)

*Circuits.* Two facets share a triangle only in the pairs xyap-xybp (xyp), xybp-xybq (xyb), xybq-xyqc (xyq), xabc-yabc (abc). These four triangles are distinct, each lies in just two facets, and the pairs form a path on four facets and a separate edge. So I_2 is a forest and there is no (2,3)-circuit sequence.

*Not a (2,3)-tree.* xuvw shares no triangle with any other facet. If it is not first in an ordering, its attachment has no triangle; if it is first, the attachment of the second facet has none.

So the answer to the question is no. (The complex has 24 triangles; a tree would have 22.) This complex does have (0,3)- and (1,3)-circuit sequences, as it must by Section 2.

## 2. The implication holds when k >= m

Let t = alpha_n(K) = p-n >= 1. No (m,n)-circuit sequence.

**Case m <= n-2.** Two facets cannot share m+2 vertices: that set would contain two distinct m-simplices, giving a circuit sequence of length 2.

* k > m: no k-simplex lies in two facets, so alpha_k = t C(n+1,k+1) = t C(n,k) + t C(n,k+1). The hypothesis gives t C(n,k+1) = C(n,k+1), and C(n,k+1) > 0, so t = 1.
* k = m: I_m(K) is a forest with t + alpha_m vertices, t C(n+1,m+1) edges and c >= 1 components, so alpha_m = t(C(n+1,m+1)-1) + c. With the hypothesis, t(C(n,m+1)-1) = C(n,m+1) - c <= C(n,m+1)-1. Since 1 <= m+1 <= n-1 and n >= 2, C(n,m+1) >= 2, so t <= 1.

In both cases K is a single n-simplex with its faces, which is a tree.

**Case m = n-1.** Then k = n-1; this is Theorem 4.10 of the paper. Direct proof: the forest count gives alpha_{n-1} = tn + c, and the hypothesis alpha_{n-1} = tn+1 gives c = 1. So I_{n-1}(K) is connected, and the facets can be ordered so that each one after the first shares an (n-1)-simplex with an earlier one. Each such facet adds at most one new vertex. The total is p = t+n = (n+1)+(t-1), so each adds exactly one, and its other n vertices form a shared (n-1)-simplex. Its attachment consists exactly of the faces of that simplex. So K is a tree. []

## 3. Counterexamples whenever 1 <= k < m <= n-1

Write C = C(n,k), B = C(n,k+1), so C(n+1,k+1) = C+B. Note B = C(n-k)/(k+1).

**Dense part.** Let q >= n+1 be prime, Q = q^(k+1), and take n+1 distinct elements a_0,...,a_n of F_q. The vertices are the (n+1)q pairs (i,y), 0<=i<=n, y in F_q. A polynomial f over F_q of degree <= k+1 gives the facet {(i,f(a_i)) : 0<=i<=n}. Two different polynomials of degree <= k+1 agree in at most k+1 points, so two facets share at most k+1 <= m vertices. For a fixed coefficient of x^(k+1), interpolation shows that each set of k+1 vertices with distinct first coordinates lies in exactly one facet from the class. Hence any family of t_0 facets (Q <= t_0 <= q^(k+2)) that contains a whole class uses all (n+1)q vertices and has exactly (C+B)Q k-simplices.

**Pendant facets.** Add M facets one after another; the i-th is an s_i-subset of one fixed facet of the dense part (0 <= s_i <= k) with n+1-s_i new vertices. It shares at most k vertices with any other facet, so all its C+B k-simplices are new.

**Circuits.** Any two facets of the resulting complex K share at most k+1 <= m vertices, so no m-simplex lies in two facets, I_m(K) is a forest, and K has no (m,n)-circuit sequence. Also K has at least two facets, and no two share an (n-1)-simplex (as n > m), so K is not an (n-1,n)-tree.

**Counting.** We need

* t_0+M = p-n with p = (n+1)q + sum(n+1-s_i), that is sum(n-s_i) = t_0-(n+1)q+n;
* (C+B)(Q+M) = (t_0+M)C + B.

Put t_0 = Q+jB with an integer j >= 0. The second equation becomes BQ+BM = jBC+B, i.e. **M = jC+1-Q**. Since each n-s_i can be any integer in [n-k,n], the first equation can be solved iff M >= 0 and

    (n-k) M <= Q + jB - (n+1)q + n <= n M.

With w = jC, jB = w(n-k)/(k+1), and n - (n-k)/(k+1) = k(n+1)/(k+1), the two inequalities read

    (k+1)/k * (Q-q)  <=  w  <=  (k+1)/k * ((n-k+1)Q - (n+1)q + k)/(n-k).

(Upper bound: (n-k)(w+1-Q) <= Q + w(n-k)/(k+1) - (n+1)q + n iff w(n-k)k/(k+1) <= (n-k+1)Q - (n+1)q + k. Lower bound: w k(n+1)/(k+1) >= (n+1)(Q-q).) The length of this interval is

    (k+1)/k * (Q - (k+1)q + k)/(n-k),

which tends to infinity with q because Q = q^(k+1) and k >= 1. So for all large primes q it contains a multiple w = jC of C. Take the smallest one. Then w >= (k+1)/k (Q-q) >= Q-1 for large q, so M >= 0. Also w = (k+1)Q/k + O(1) - (k+1)q/k gives t_0 = Q + w(n-k)/(k+1) <= (n/k)Q + O(1), which is at most qQ = q^(k+2) for large q. So all conditions are met for all large primes q, giving infinitely many counterexamples. []

## 4. Checks

`verify.py` (output below) checks the example of Section 1, builds the complexes of Section 3 for five pairs (n,k) and checks both counts and, for every m, whether I_m is a forest; finds valid parameters for all 1<=k<=n-2, 3<=n<=8; and tests Section 2 on all complexes with (n,p) = (2,4),(2,5),(3,5),(3,6),(4,6),(4,7), with the tree property tested from the definition.

    Part 1
    [10, 24, 24, 7] hyp k=1: True circuit-free m=0,1,2: [False, False, True] tree: False
    Part 2
    n,k = (3, 1) (q,j,t0,M) = (5, 14, 67, 18) p = 88 facets = 85 circuit-free m: [2]
    n,k = (4, 1) (q,j,t0,M) = (5, 10, 85, 16) p = 105 facets = 101 circuit-free m: [2, 3]
    n,k = (4, 2) (q,j,t0,M) = (5, 30, 245, 56) p = 305 facets = 301 circuit-free m: [3]
    n,k = (5, 1) (q,j,t0,M) = (7, 17, 219, 37) p = 261 facets = 256 circuit-free m: [2, 3, 4]
    n,k = (5, 2) (q,j,t0,M) = (7, 51, 853, 168) p = 1026 facets = 1021 circuit-free m: [3, 4]
    Part 3
    (2, 4) instances with k>=m: 6 failures: 0
    (2, 5) instances with k>=m: 70 failures: 0
    (3, 5) instances with k>=m: 10 failures: 0
    (3, 6) instances with k>=m: 200 failures: 0
    (4, 6) instances with k>=m: 15 failures: 0
    (4, 7) instances with k>=m: 455 failures: 0

`solution.lean` formalises the question for n >= 3 with the paper's definitions and proves its negation with the complex of Section 1.

## 5. Prior art and what remains uncertain

Web searches by title, authors and content found only the paper itself and its earlier version. GitHub issue and repository searches for the arXiv number returned nothing; the GitHub issue search by content was refused by rate limits. Zenodo, Semantic Scholar and the Palomar registry could not be opened. So novelty is not certain. The Theorem of Sections 2 and 3 is proved here by hand and tested by computer, not in Lean.

## References

1. G. Kottari, N. Sahni, *Structural Characterisations of (n-1,n)-Trees*, arXiv:2508.17854v3.
2. A. K. Dewdney, *Higher-dimensional tree structures*, J. Combin. Theory Ser. B 17 (1974), 160-169 (cited through [1], not consulted).
