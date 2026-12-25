# Forbidding the nested and the crossing k-matching: the answer to Question 4.1 is no

**Source.** J. Barát, A. Freschi, G. Tóth, *Matchings avoiding ordered patterns*, arXiv:2512.15461v2, Question 4.1:
"Is it the case that ex_<(n, {Nest-M_k, Cross-M_k}) = ex_<(n, ¬Sep-M_k)?" The context is n ≥ 2k.

**Definitions.** Graphs have vertex set [n] with its natural order; ex_<(n, F) is the maximum number of edges with no
order-preserving copy of a member of F. Two disjoint edges are separated if their intervals are disjoint, nested if one
interval contains the other, crossing otherwise. Nest-M_k and Cross-M_k are the k-matchings with all pairs nested,
respectively crossing. ¬Sep-M_k is the family of k-matchings with no separated pair.

**Verdict.** No. Write L(n,k) for the left side and R(n,k) for the right side. For k = 2 the two families coincide.
For **every** k ≥ 3 and **every** n ≥ 2k we have L(n,k) > R(n,k), and the difference grows linearly in n.
For odd k the left side is determined exactly.

## 1. The smallest counterexample: k = 3, n = 6

A 3-matching on 6 vertices uses all of them. The only nested one is {16, 25, 34}, the only crossing one is
{14, 25, 36}. Both contain 25, so K_6 minus the edge 25 contains neither, and L(6,3) ≥ 14 (in fact = 14, as K_6 itself
contains both).

The matchings {14, 25, 36} and {15, 26, 34} have no separated pair and share no edge. A graph avoiding ¬Sep-M_3 misses
an edge of each, so R(6,3) ≤ 13. (Adding {16, 24, 35} gives R(6,3) ≤ 12, which is the exact value.)

This already settles the question as asked. It is what the Lean file proves.

**The same for all k ≥ 3 at n = 2k.** The only nested k-matching is {i, 2k+1-i} and the only crossing one is {i, k+i}
(i = 1..k). They share an edge when 2i = k+1, so they can be destroyed by deleting one edge (k odd) or two edges
(k even), and L(2k,k) ≥ C(2k,2) - 2. The k matchings {i, k+1+((i+j) mod k)}, j = 0..k-1, are pairwise edge-disjoint and
have no separated pair (each edge joins [k] to its complement). So R(2k,k) ≤ C(2k,2) - k < L(2k,k).

## 2. All n ≥ 2k

**Theorem 1.** For odd k ≥ 3 and n ≥ 2k, L(n,k) = 2(k-1)n - (k-1)(2k-1), which equals ex_<(n, Nest-M_k).

**Theorem 2.** For even k ≥ 4 and n ≥ 2k, L(n,k) ≥ (2k-3)n + ⌈n/2⌉ - 2(k-1)².

**Construction.** Put m = ⌊(k-1)/2⌋ and let A consist of the first m and the last m vertices. G has all edges that meet
A, and those edges xy (x < y) inside the middle interval [m+1, n-m] that satisfy

- k odd (k = 2m+1): y - x ≤ k-1;
- k even (k = 2m+2): y - x ≤ k-1, or y - x = k and x - m is odd.

*No nested k-matching.* Let x_1 < ... < x_k < y_k < ... < y_1 with edges x_i y_i. Then x_{m+1} ≥ m+1 and
y_{m+1} ≤ n-m, so the edge x_{m+1} y_{m+1} lies in the middle interval. Its length is at least 2(k-m-1)+1 = 2k-2m-1.
This is k for odd k (allowed: at most k-1) and k+1 for even k (allowed: at most k). Contradiction.

*No crossing k-matching.* Let x_1 < ... < x_k < y_1 < ... < y_k with edges x_i y_i. Strictly between x_i and y_i lie
x_{i+1},...,x_k and y_1,...,y_{i-1}, which are k-1 vertices. So every edge has length at least k, and

  (*) if y_i - x_i = k, then x_i, x_{i+1}, ..., x_k, y_1, ..., y_i are consecutive integers.

For odd k every middle edge is shorter than k, so each of the k disjoint edges meets A, but |A| = k-1. Contradiction.
For even k, consider the edges with index i = m+1 and i = m+2 (note m+2 ≤ k). Since x_i ≥ i ≥ m+1 and
y_i ≤ n-(k-i) ≤ n-m (as k-i ≥ k-m-2 = m), both edges lie in the middle interval. So both have length exactly k,
and x_{m+1}-m and x_{m+2}-m are both odd. By (*) for i = m+1, x_{m+2} = x_{m+1}+1. Contradiction.

*Number of edges.* C(n,2) - C(n-2m,2) = 2mn - m(2m+1) edges meet A. The middle interval has N = n-2m ≥ k vertices and
contains (k-1)N - k(k-1)/2 edges of length at most k-1.

- k odd, 2m = k-1: the sum is (k-1)n - k(k-1)/2 + (k-1)(n-k+1) - k(k-1)/2 = 2(k-1)n - (k-1)(2k-1).
- k even, 2m = k-2: among the N-k = n-2k+2 left endpoints of edges of length k, ⌈(n-2k+2)/2⌉ = ⌈n/2⌉-k+1 are used.
  The sum is (k-2)n - (k-1)(k-2)/2 + (k-1)(n-k+2) - k(k-1)/2 + ⌈n/2⌉ - k + 1 = (2k-3)n + ⌈n/2⌉ - 2(k-1)².

*Upper bound in Theorem 1.* L(n,k) ≤ ex_<(n, Nest-M_k) = 2(k-1)n - (k-1)(2k-1) by Dujmović and Wood (Theorem 1.7 of the
paper). In short: the edges xy with x+y fixed are pairwise nested, so at most min(k-1, size) of each such class are
present, and summing over the classes gives this number. ∎

**Theorem 3.** L(n,k) > R(n,k) for all k ≥ 3 and n ≥ 2k.

*Proof.* We use the upper bound of Theorem 2.1 of the paper, in the form given in its Table 1:
R(n,k) = (3/2)(k-1)n - (1/2)(2k-1-r)(k-1+r), where r is the residue of n+1 modulo k. For 0 ≤ r ≤ k-1 the product
(2k-1-r)(k-1+r) is concave in r, with value (2k-1)(k-1) at r = 0 and 2k(k-1) at r = k-1, so it is at least
(2k-1)(k-1). Hence R(n,k) ≤ (3/2)(k-1)n - (k-1)(2k-1)/2.

- k odd: L - R ≥ (k-1)n/2 - (k-1)(2k-1)/2 = (k-1)(n-2k+1)/2 > 0.
- k even: using ⌈n/2⌉ ≥ n/2, L - R ≥ (2k - 5/2 - (3/2)(k-1))n - 2(k-1)² + (k-1)(2k-1)/2
  = (k-2)n/2 - (k-1)(2k-3)/2. For n ≥ 2k this is at least (2k(k-2) - (k-1)(2k-3))/2 = (k-3)/2 > 0. ∎

The gap is therefore at least about (k-1)n/2 for odd k and (k-2)n/2 for even k.

**Remark on Theorem 2.1.** The displayed formula of Theorem 2.1 (first clique of size 2k-1-{n+1}_k) does not agree with
Table 1 for all n: for k = 3, n = 6 it gives 15, the size of K_6, while Table 1 gives 12. The first clique should have
k-1+{n+1}_k vertices, so that the construction ends with exactly n vertices. Table 1 is the version used here, and exact
computations for k = 3, n = 6..10 and k = 4, n = 8, 9 agree with it. Section 1 does not depend on Theorem 2.1.

## 3. Computations

`check.py` (Python, networkx, ortools).

- Without arguments it builds the graphs of Section 2 for k = 3..9, n = 2k..2k+18, and confirms the edge counts, the
  absence of nested and crossing k-matchings, and the strict inequality with Table 1. The pattern routines are first
  compared with brute force on 300 random graphs on 7 vertices.
- `check.py exact` computes optima with CP-SAT (all reported optimal; output in `exact_output.txt`):

| k | n | L (exact) | construction | R (exact, or Table 1) |
|---|---|---|---|---|
| 3 | 6, 7, 8, 9, 10 | 14, 18, 22, 26, 30 | the same | 12, 15, 19, 21, 24 (exact) |
| 4 | 8, 9 | 26, 32 | the same | 24, 28 (exact) |
| 4 | 10, 11, 12 | 37, 43, 48 | the same | 33, 39, 42 (Table 1) |
| 5 | 10, 11 | 44, 52 | the same | 40, 45 (Table 1) |
| 6 | 12, 13, 14 | 64, 74, 83 | the same | 60, 66, 73 (Table 1) |

## 4. What remains open

For even k ≥ 4 the exact value of L(n,k) is not proved. The bound of Theorem 2 is attained in all eight cases computed
(k = 4, n = 8..12; k = 6, n = 12..14), which suggests equality, but there is no proof here of the upper bound; the known
nested bound is larger by ⌊n/2⌋ - k + 1.

## 5. Lean

`solution.lean` formalises ordered copies, ex_<, the three pair types and the three matching families, states the
question as an assertion for all k ≥ 1 and n ≥ 2k, and proves its negation through k = 3, n = 6 (left side at least 14,
right side at most 13). Theorems 1 to 3 are not formalised.

## 6. Prior art

Trackers and GitHub: the only hit for the paper is Formal Conjectures PR 9433, whose title concerns the Ramsey problem
for non-nested matchings (another statement). GitHub searches by content were partly refused by rate limits. Zenodo, the Palomar registry and
Semantic Scholar could not be opened. Three web searches found no answer. arXiv:2609.14484 (minimum blockers and extremal
graphs for nonnested matchings) cites the paper; a text search of it found no treatment of this question.

## References

1. J. Barát, A. Freschi, G. Tóth, Matchings avoiding ordered patterns, arXiv:2512.15461v2.
2. V. Dujmović, D. R. Wood, On linear layouts of graphs (the nested bound; cited through [1], Theorem 1.7).
3. Minimum blockers and extremal graphs for nonnested matchings, arXiv:2609.14484v2.
