# The largest kernel-perfect number of an n-vertex digraph

**Source.** J. Ai, X. Liu, F. Peng, *A variable version of the quasi-kernel conjecture*, arXiv:2406.04887v2 (Electron. J. Combin. 32(2) (2025), P2.53), Question 1.13: "Which graphs have the largest kp(D)? Can this number be linear w.r.t n?"

**Verdict.** Answered. The number cannot be linear. The maximum M(n) of kp(D) over n-vertex digraphs is Theta(n/log n). It is always attained by a tournament, and it equals the largest dichromatic number of an n-vertex tournament.

**What is new and what is not.** The new step is the reduction to tournaments (Theorem 1), which is short. For tournaments, the order n/log n is a classical result credited to Erdős and Moser. The proof below is nevertheless self-contained.

## Definitions

Digraphs are finite and loopless; opposite arcs u->v, v->u (digons) are allowed, as in the paper. A kernel of D is an independent set K such that every vertex outside K has an out-neighbour in K. D is kernel-perfect (KP) if every induced subdigraph has a kernel. kp(D) is the least k such that V(D) can be partitioned into k KP sets. A tournament has exactly one arc between any two vertices. dic(D) is the dichromatic number (partition into acyclic sets).

Call a set S *good* in D if every nonempty U in S contains a vertex v such that, for all u in U, v->u implies u->v.

## Lemma A. Good sets are kernel-perfect.

Induct on |U| for U in S. If U is empty, take the empty kernel. Otherwise take v as in the definition, and let U' be the set of u in U with u != v and no arc u->v. By induction D[U'] has a kernel K'. Put K = K' + v. No vertex of U' has an arc to v; by the choice of v there is then no arc from v to U' either, so K is independent. A vertex of U outside K either has an arc to v, or lies in U' and has an arc to K'. QED

## Lemma B. In a tournament T, a set S is KP iff T[S] is transitive.

If T[S] is transitive, the last vertex of each nonempty subset has no out-neighbour in it, so S is good. Conversely, let S be KP. An independent set in a tournament has at most one vertex, so each nonempty U in S has a kernel {w}, and all other vertices of U point to w. Removing w and repeating orders S transitively. QED

Hence kp(T) = dic(T) for tournaments.

## Theorem 1. Each digraph D has a tournament T on the same vertices with kp(D) <= kp(T).

Order the vertices. For each pair joined by exactly one arc of D, keep that arc. For each nonadjacent pair and each digon, put the arc from the smaller to the larger vertex. This gives T. Let S be KP in T. For nonempty U in S there is w in U to which all other vertices of U point in T. Suppose w->u in D but not u->w. Then w->u is an arc of T, contradicting u->w in T. So S is good in D, hence KP in D by Lemma A. A partition into KP sets of T is therefore one into KP sets of D. QED

Consequently **M(n) = max dic(T) over n-vertex tournaments T**. Combined with the known smallest tournaments of dichromatic number 2, 3, 4 and 5, which have 3, 7, 11 and 19 vertices (3, 4: Neumann-Lara; 5: Bellitto, Bousquet, Kabela, Pierron, a computer-assisted proof), this gives

| n | 1-2 | 3-6 | 7-10 | 11-18 | 19 |
|---|---|---|---|---|---|
| M(n) | 1 | 2 | 3 | 4 | 5 |

(M is nondecreasing and M(n+1) <= M(n)+1.) The table relies on those papers and is not part of the Lean proof.

## Theorem 2. For all n >= 2, (log 2 / 4) n/log n <= M(n) <= 4 n/log n.

**Upper bound.** *Any 2^k vertices contain a good set of size k+1.* Induct on k; k = 0 is clear. Given 2^(k+1) vertices, pick v. Each other vertex u lies in
A = {u : u->v implies v->u} or B = {u : v->u implies u->v}. As |A|+|B| >= 2^(k+1)-1, one of them has at least 2^k vertices and contains a good set T of size k+1. Then T+v is good:

- T in B: a set U containing v can use v itself.
- T in A: for U containing v and another vertex, use the vertex w chosen for U-v; if w->v then v->w by the definition of A.

Remove such sets from an n-vertex digraph while at least 2^k vertices remain, then use singletons. This gives kp(D) <= n/(k+1) + 2^k. Take L = floor(log2 n), k = floor(L/2). Then k+1 >= (L+1)/2 >= (log n)/2 (as log 2 <= 1), so the first term is at most 2n/log n. Also 2^k <= sqrt(n) <= 2n/log n, because log n = 2 log sqrt(n) <= 2 sqrt(n).

**Lower bound.** Let k = 2L+3. A fixed sequence of k distinct vertices is transitive in the given order in a fraction 2^(-k(k-1)/2) of all tournaments on n labelled vertices, and there are at most n^k sequences. Since n < 2^(L+1), n^k < 2^((L+1)k) = 2^(k(k-1)/2). So some tournament T has no transitive set of size k. By Lemma B each KP set of T has at most 2L+2 <= 4L vertices, so n <= 4L kp(T). With L <= log n / log 2 the bound follows. QED

**Corollary.** kp(D) <= 4n/log n = o(n), so kp is not linear in n.

**Constants.** Optimising the same argument gives (1/2 - o(1)) n/log2 n <= M(n) <= (1 + o(1)) n/log2 n: for the upper bound take k = floor(log2 n - 3 log2 log2 n); for the lower bound every KP set of a suitable T has at most 2 log2 n + O(1) vertices. This remark is not in the Lean file.

## Checks

`check.py` (in this folder) verifies kp(D) <= kp(T) and Lemma B on all digraphs with at most 4 vertices and on random ones with 5 to 7; it computes the maximum over all tournaments with 5 and 6 vertices (2), and kp of the Paley tournaments on 7 and 11 vertices (3 and 4). All agree with the table.

`solution.lean` contains Theorem 1, Theorem 2 with the lower and upper constants stated existentially, and the corollary. The checker accepted it: id `own_arXiv_2406_04887_Question_1_13_04b62fa7`, axioms propext, Classical.choice, Quot.sound.

## What remains open or uncertain

- The exact value of M(n) for large n, the asymptotic constant (between 1/2 and 1 in units of n/log2 n by the above), and a description of all extremal digraphs.
- Prior art: web searches and GitHub searches found no earlier answer to the question. One of the GitHub keyword searches was rate-limited; Zenodo, Semantic Scholar and the Palomar registry could not be opened. The argument is short, so an unnoticed earlier remark is possible.

## References

- J. Ai, X. Liu, F. Peng, arXiv:2406.04887 (read).
- T. Bellitto, N. Bousquet, A. Kabela, T. Pierron, *The smallest 5-chromatic tournament*, arXiv:2210.09936 (introduction consulted; source for the small values and for the credits to the next two items).
- P. Erdős, L. Moser, *On the representation of directed graphs as unions of orderings*, 1964 (not opened; cited through the previous item).
- V. Neumann-Lara, 1994, on the 3- and 4-chromatic tournaments of smallest order (not opened; cited through arXiv:2210.09936).
