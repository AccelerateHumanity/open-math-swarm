# A counterexample to Conjecture 5.1 of Liu and Ning (arXiv:2307.14629)

**Source.** L. Liu, B. Ning, *Spectral Turán-type problems on sparse spanning graphs*, arXiv:2307.14629v1,
Conjecture 5.1. (I read the arXiv version, not the journal version in Discrete Math. 349 (2026).)

**Statement.** Let k be a fixed positive integer and n be a sufficiently large integer. Let F be a graph such
that ex(n,F) = n²/2 − kn + O(1). Then SPEX(n,F) ⊆ EX(n,F).

EX(n,F) and SPEX(n,F) are the sets of n-vertex graphs without a (not necessarily induced) subgraph F that have
the maximum number of edges, respectively the maximum adjacency spectral radius λ. F may depend on n, as in the
paper's Theorem 1.2 (for a fixed F the hypothesis never holds). "O(1)" and "n large" are read as: for all k and
C there is N such that the claim holds for all n ≥ N and all F with |ex(n,F) − (n²/2 − kn)| ≤ C.

**Verdict.** False for every k ≥ 1. For k = 1 the friendship graph on n vertices is a counterexample for every
odd n ≥ 7, and SPEX(n,F) and EX(n,F) are even disjoint. The case k = 1 is formalized in Lean (`solution.lean`);
Theorem 2 (all k) is proved here on paper only.

Notation: F_s = K_1 ∨ sK_2 (s triangles with a common vertex), with 2s+1 vertices; G^c is the complement of G.

## Theorem 1 (k = 1)

Let s ≥ 3, n = 2s+1. Then ex(n,F_s) = 2s² − 1 = n²/2 − n − 1/2, and SPEX(n,F_s) ∩ EX(n,F_s) = ∅.

**Lemma A.** A graph on 2s ≥ 2 vertices with at most 2s−2 missing edges has a perfect matching.
*Proof.* K_{2s} is the disjoint union of 2s−1 perfect matchings; one of them contains no missing edge. ∎
(The Lean proof uses an induction on s instead.)

**Proof of Theorem 1.** F_s has n vertices, so a graph G on n vertices contains F_s if and only if it has a
universal vertex u such that G − u has a perfect matching.

*Graphs without a universal vertex.* They are F_s-free, and Δ(G) ≤ n−2, so 2e(G) ≤ n(n−2) = 4s²−1 and
e(G) ≤ 2s²−1. Equality occurs: let G^c consist of s−1 disjoint edges and a path with two edges. Then
e(G) = C(n,2) − (s+1) = 2s²+s−s−1.

*F_s-free graphs with a universal vertex u.* G − u has no perfect matching, so by Lemma A at least 2s−1 edges are
missing and e(G) ≤ 2s²+s−(2s−1) = 2s²−s+1 < 2s²−1, because s ≥ 3.

So ex(n,F_s) = 2s²−1, and every G ∈ EX(n,F_s) has no universal vertex, whence λ(G) ≤ Δ(G) ≤ n−2.

*A better graph for λ.* Let P be K_{n−1} plus one new vertex joined to one vertex of the clique. A copy of F_s in P
would use all n vertices, but P has a vertex of degree 1 and δ(F_s) = 2. So P is F_s-free. P is connected and
properly contains K_{n−1}, so λ(P) > λ(K_{n−1}) = n−2. (Directly: λ(P) is the largest root of
(μ²−1)(μ−n+3) − (n−2)μ, whose value at μ = n−2 is −1.)

Hence every member of SPEX(n,F_s) has λ > n−2, and no member of EX(n,F_s) does. ∎

The hypothesis of the conjecture holds with k = 1 and error term exactly −1/2, so the conjecture is false.

**Smallest case.** For n = 7, F_3: ex = 17 with a unique extremal graph, λ = 4.8809; spex = 5.0340, attained
only by K_6 plus a pendant edge, which has 16 edges (checked over all 1044 graphs on 7 vertices).

## Theorem 2 (every k)

Let m ≥ 1 be fixed, n ≡ m (mod 2) large, 2s = n − m, F = F_s (or F_s plus m−1 isolated vertices, to have exactly
n vertices; this does not change F-freeness of n-vertex graphs). Then ex(n,F) = ⌊n(n−m−1)/2⌋ and
SPEX(n,F) ∩ EX(n,F) = ∅. With m = 2k−1 this gives ex(n,F) = n²/2 − kn + O(1), so the conjecture fails for every
positive integer k; even m gives the half-integers k = 3/2, 5/2, ….

**Lemma B.** Fix C. If n is large and H is a graph on an even number of vertices, with δ(H) ≥ n/4 and at most Cn
missing edges, then H has a perfect matching.
*Proof.* Let M be a maximum matching and suppose x ≠ y are unmatched. All neighbours of x and of y are matched. Let
P_x, P_y be the sets of M-partners of the neighbours of x, respectively y; both have at least n/4 elements. If
b ∈ P_x, c ∈ P_y, b ≠ c and bc ∈ E(H), let a, d be the partners of b, c. If b, c are not partners of each other,
x a b c d y is an augmenting path. If they are, then a = c and d = b, so x ~ c and y ~ b, and x c b y is an
augmenting path. Both are impossible, so all pairs {b,c} with b ∈ P_x, c ∈ P_y, b ≠ c are missing edges; there are
at least (n/4)(n/4 − 1)/2 of them, more than Cn for n large. ∎

**Proof of Theorem 2.** If Δ(G) ≤ n−m−1 = 2s−1, then G is F_s-free, since Δ(F_s) = 2s. Graphs with
⌊n(n−m−1)/2⌋ edges and Δ ≤ n−m−1 exist. If mn is even, take the complement of an m-regular graph. If m and n are
odd, let the complement be the circulant on Z_n with distances 1,…,(m−1)/2, plus (n+1)/2 edges covering all
vertices of the Hamilton cycle formed by the distance (n−1)/2.

Now let G be F_s-free with e(G) ≥ ⌊n(n−m−1)/2⌋, so e(G^c) ≤ (mn+1)/2. I show Δ(G) ≤ n−m−1; this gives the value
of ex, and the same bound on Δ for all members of EX(n,F).

Let B be the set of vertices of degree at least 2n/3 in G^c, A the other vertices, b = |B|.

(i) *Every vertex u has at most 2s−1 neighbours in A.* Otherwise take a set X of 2s of them. Each vertex of X has at
least 2s−1−2n/3 ≥ n/4 neighbours in X, and G[X] misses at most (mn+1)/2 edges. By Lemma B, G[X] has a perfect
matching, which together with u forms F_s.

(ii) So every u ∈ A has at least (n−b−1) − (n−m−1) = m−b non-neighbours in A.

(iii) If b ≥ m, then m vertices of B alone give e(G^c) ≥ 2mn/3 − C(m,2) > (mn+1)/2, a contradiction.
If 1 ≤ b < m, then counting the edges of G^c that meet B and those inside A,
e(G^c) ≥ 2bn/3 − C(b,2) + (n−b)(m−b)/2 = mn/2 + bn/6 − O(1) > (mn+1)/2, a contradiction.

So b = 0, A = V(G), and (i) says Δ(G) ≤ 2s−1 = n−m−1.

Hence λ(G) ≤ n−m−1 for every G ∈ EX(n,F). Let P be K_{n−m} with a pendant edge attached, together with m−1
isolated vertices (n vertices in total). F_s is connected with 2s+1 = n−m+1 vertices, so a copy in P would span the
large component, which has a vertex of degree 1, while δ(F_s) = 2. So P is F_s-free, and
λ(P) > λ(K_{n−m}) = n−m−1. ∎

## Remarks

1. For k = 1 the counterexample has no isolated vertices. For k ≥ 2, an n-vertex F without isolated vertices never
   satisfies the hypothesis: K_{n−1} ∪ K_1 is F-free, so ex(n,F) ≥ n²/2 − 3n/2 + 1.
2. The conjecture omits the bound Δ(F) ≤ √n/40 of the paper's Theorem 1.2. Theorem 1.2 is not affected. In its range
   ex(n,F) = C(n−1,2) + δ(F) − 1 = n²/2 − 3n/2 + δ(F), which is never n²/2 − kn + O(1) with an integer k and n large.
3. Not settled here: whether SPEX(n,F) ⊆ EX(n,F) for n-vertex F without isolated vertices under a weaker bound on
   Δ(F), for example Δ(F) = o(n).

## Verification

`python3 verify.py` checks n = 7 over all graphs, Lemma A for 2s = 4, 6, 8 over all sets of at most 2s−2 missing
edges, and computes λ for both graphs of Theorem 1 up to n = 101. `solution.lean` proves the negation of the
conjecture (k = 1, C = 1, all odd n ≥ 7), with Mathlib's `extremalNumber` and `spectralRadius`. Theorem 2 was
checked by hand only.

## Prior art

Web searches, public trackers and recent arXiv papers showed no earlier resolution. Hao and Li (arXiv:2411.16143)
quote the conjecture as open (their Conjecture 1). arXiv:2609.37208 disproves a different conjecture (Fang–Lin,
fixed F). Zenodo, Semantic Scholar and the Palomar registry could not be searched;
the GitHub searches found nothing.

## References

- L. Liu, B. Ning, arXiv:2307.14629.
- N. Alon, R. Yuster, The Turán number of sparse spanning graphs, J. Combin. Theory Ser. B 103 (2013) 337–343 (as quoted by Liu and Ning).
- Y. Hao, S. Li, Turán-type problems on [a,b]-factors of graphs, and beyond, arXiv:2411.16143.
