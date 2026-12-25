# Complements of graphs with maximum degree o(n) are generically (1-o(1))n-rigid

**Source.** J. Haslegrave, P. Michaeli, A. Nixon, *Rigidity of complements of bounded-degree graphs*, arXiv:2609.05058v1, Conjecture 1.7.

**Statement.** For an n-vertex graph G let rig(G) be the largest d <= n-1 such that G is generically d-rigid (every graph is generically 0-rigid). Let D = D(n) = o(n). Then, uniformly over all n-vertex graphs F with Delta(F) <= D, rig(complement of F) = (1-o(1)) n.

**Verdict.** The conjecture is true. The proof below is complete, and statement and proof are checked in Lean 4 (`solution.lean`, checker id `own_arXiv_2609_05058_Conjecture_1_7_27da9fac`, axioms propext, Classical.choice, Quot.sound).

## Result

**Theorem.** Let F be a graph on n vertices with maximum degree Δ, and let m satisfy 4Δ < m, nΔ < m² and 2m < n. Then the complement G of F is generically (n-1-2m)-rigid.

Taking m = max(4Δ, floor(sqrt(nΔ))) + 1, and using Δ <= sqrt(nΔ), gives

    rig(G) >= n - 3 - 8 sqrt(nΔ)

(trivially true if 2m >= n). With Δ <= D = o(n) this is (1-o(1))n, uniformly in F, and rig(G) <= n-1 by definition. This proves Conjecture 1.7.

The order of the error term is right for Δ-regular F: with d = n-1-r, Maxwell's bound d n - C(d+1,2) <= |E(G)| is equivalent to r(r+1)/2 >= |E(F)| = nΔ/2, so n - 1 - rig(G) >= sqrt(nΔ) - 1.

## Proof

Notation: V is the vertex set. For p : V -> K^d let P = [1 p] be the n x (d+1) matrix with rows (1, p_u). For m x n matrices Y, Z over a field K (columns indexed by V), say that (Y,Z) is *F-independent* if the only n x n matrix C with C_uv = 0 for all non-adjacent (u,v) of F (in particular zero diagonal) and Y C Z^T = 0 is C = 0. Equivalently, the tensors y_u ⊗ z_v over the arcs (u,v) of F are linearly independent.

### Step 1. F-independence gives infinitesimal rigidity

Let q : V -> R^d and suppose Y [1 q] = 0 = Z [1 q] with (Y,Z) F-independent. Let w be a velocity with <q_u - q_v, w_u - w_v> = 0 for all edges uv of G. Put C_uv = <q_u - q_v, w_u - w_v>. Then C vanishes on the diagonal and on the edges of G, so it is supported on F. Expanding,

    C_uv = <q_u,w_u> + <q_v,w_v> - <q_u,w_v> - <w_u,q_v>.

In Y C Z^T the first term has the factor sum_v z_v = 0, the second sum_u y_u = 0, the third sum_u q_u y_u^T = 0, the fourth sum_v q_v z_v^T = 0. So Y C Z^T = 0 and C = 0: w preserves all distances to first order.

### Step 2. Finite fields: F-independent pairs exist

Let K = F_q, and choose Y, Z uniformly at random (m x n each). Assume 4Δ < m, nΔ < m², 2m < n.

*Counting C.* Let C != 0 be supported on F, of rank p >= 1. Choose p rows I and p columns J that are bases of the row space and column space. C is determined by I, J and its entries in the rows I and the columns J: if C' has the same data, row u of C is a·C_I and row u of C' is a'·C_I; the two agree on the columns J, and every column of C_I is a combination of its columns in J, so they agree everywhere. Hence for given I, J there are at most q^e such C, with e <= min(2pΔ, nΔ).

*Counting (Y,Z) for fixed C.* Suppose Y C Z^T = 0 and rank(YC) = k; then k <= min(m,p). Some k rows of YC form a basis of its row space. For a fixed choice of these rows, the k rows of Y are arbitrary (q^{kn}); each other row y of Y has yC in a given k-dimensional space, giving q^{k+n-p} choices; and each row of Z is orthogonal to the row space of YC, giving q^{n-k} choices. So there are at most q^{2mn-f} pairs, where f = (m-k)(p-k) + mk = mp - k(p-k).

*Comparison.* f > e in all cases.
- If p <= 2m, then f >= mp - p²/4 >= mp/2 > 2pΔ >= e.
- If p > 2m, then f - m² = (m-k)(p-m-k) >= 0, so f >= m² > nΔ >= e.

So each choice of (I, J, rows of Y) accounts for at most q^{2mn-1} pairs, and at most 2^n·2^n·2^m·q^{2mn-1} pairs are not F-independent.

*Kernel condition.* Let X be the 2m x n matrix with the rows of Y and Z. For a vertex u, suppose e_u = sX with s_i != 0. Then row i of X is determined by s and the other rows, so there are at most q^{2m+(2m-1)n} <= q^{2mn-1} such X (as 2m < n). Over all u, i this is at most 2mn·q^{2mn-1}.

Hence for a prime q > 2^{2n+m} + 2mn there is an F-independent pair (Y,Z) such that no e_u lies in the row space of X. Then for each u there is a vector in ker X with nonzero u-coordinate, and since q > n there is a single λ in ker X with all coordinates nonzero. Multiply column u of Y and Z by λ_u for each u. This preserves F-independence (replace C by diag(λ) C diag(λ)), and now the all-one vector is in ker X.

Let d = n-1-2m. As dim ker X >= n-2m = d+1, there are d further vectors in ker X which together with the all-one vector are linearly independent. They form p0 : V -> F_q^d with Y[1 p0] = Z[1 p0] = 0 and [1 p0] of full column rank.

### Step 3. Transfer to generic real points

F-independence says that the matrix T(Y,Z) with rows y_u ⊗ z_v (arcs (u,v)) has a right inverse S. Let L be a left inverse of [1 p0]. Lift Y, Z, S, L arbitrarily to integer matrices. For P = [1 p] with p having indeterminate entries, put

    Y(p) = det(LP) Y - Y P adj(LP) L,   and Z(p) likewise.

Then Y(p) P = 0 = Z(p) P identically. The polynomial Ψ(p) = det(LP) · det(T(Y(p),Z(p)) S) has integer coefficients, and modulo q at p0 it equals 1, since there LP = 1, Y(p0) = Y and Z(p0) = Z. So Ψ != 0, and Ψ(p) != 0 for every generic real p. Hence every generic p is *good*:

> there are real Y, Z, S, L with Y[1 p] = Z[1 p] = 0, det(T(Y,Z)S) != 0 and L[1 p] = 1.

### Step 4. Good frameworks (G,p) are rigid

(a) *Goodness depends only on the distances.* If the p'_u have the same pairwise distances as the p_u, then for a row x with sum x_u = 0 we have |sum x_u p_u|² = -½ sum_{u,v} x_u x_v |p_u-p_v|², so x[1 p] = 0 iff x[1 p'] = 0. Thus the same Y, Z, S work for p', and [1 p'] has the same rank as [1 p], so it has a left inverse.

(b) *Near a good p, all q are infinitesimally rigid.* With the certificate of p, the function q -> det(T(Y(q),Z(q))S) is continuous and nonzero at p, because Y(p) = Y and Z(p) = Z. Where it is nonzero, Step 1 applies to Y(q), Z(q).

(c) *Averaging.* If q has the same G-edge lengths as p, and (G,(p+q)/2) is infinitesimally rigid, then all distances agree. Indeed, for the velocity w = q-p at the midpoint, <(p+q)_u/2 - (p+q)_v/2, w_u-w_v> = ½(|q_u-q_v|² - |p_u-p_v|²); this vanishes on the edges of G, hence for all pairs.

Let γ : [0,1] -> (R^d)^V be a continuous motion from p preserving the lengths of the edges of G. The set U of times t at which all pairwise distances of γ(t) equal those of p is closed and contains 0. It is open: if s is in U then γ(s) is good by (a), for t near s the midpoint of γ(s) and γ(t) is infinitesimally rigid by (b), and t is in U by (c). So U = [0,1], and (G,p) is rigid. This proves the theorem. ∎

## Lean

`Statement` uses the paper's own definitions: a framework is rigid if every continuous motion preserving the edge lengths preserves all pairwise distances; p is generic if its coordinates are algebraically independent over Q; generic d-rigidity is rigidity at every generic p ("some, equivalently every" in the paper; `exists_generic` proves that generic p exist, so the quantifier is not vacuous); rig(G) is the supremum of the d <= n-1 for which G is generically d-rigid. The conclusion is: there is η(n) -> 0, depending only on D, with |rig(complement of F) - n| <= η(n) n for all n and all F on n vertices with Δ(F) <= D(n). The theorem above is `Swarm.main`.

## Numerical check

`check.py` works modulo a prime with random points. It tests the key lemma, and the rigidity of the complement by the rank of the rigidity matrix, on disjoint unions of K_k and K_{k,k} and on random regular graphs with n = 12, 18, 24. No mismatch was found.

## Prior art and what remains uncertain

- The paper proves rig(G) >= n/2 + n/(Δ+1) - O(sqrt n + Δ²) for Δ = o(sqrt n). The minimum-degree theorem of Jordán, Liu and Villányi (arXiv:2510.25689), as quoted there, gives about n/2 - Δ.
- GitHub, our tracker copy and web searches showed no earlier proof. Zenodo and the Palomar registry were searched later (see the note at the end). Novelty is not certain.
- F-independence of (Y,Z) is a bipartite-rigidity type condition; a related lemma may exist in that literature.
- The stronger Conjectures 1.2 and 1.3 of the paper (exact Maxwell sharpness) are not addressed.

## Added after a final review (December 25, 2026)

**Related work that this text should have credited.**

- X. Zeng, *Maxwell Sharpness for Complements of Disjoint Triangles and Four-Cycles* (GitHub, ArtificialZeng/AI-Has-Taste, September 16, 2026)
  uses essentially the same method on the same source paper, for F a disjoint union of triangles and 4-cycles. It does not treat Conjecture 1.7.
- Steps 1 and 3 are close to a known duality between rigidity and tensor codes: arXiv:2405.00778 and arXiv:2503.14780.
- The key lemma of Step 2 has close relatives: Kalachev and Panteleev, arXiv:2206.09973, Theorem 1, and Dasarathy, Shah, Bhaskar and Nowak,
  arXiv:1303.6544, Theorem 1. With the duality above, the first appears to imply the conjecture. We found nobody who has said so, but an expert may
  see the result as a short corollary.

**What Lean checks.** Conjecture 1.7 and the theorem with the hypotheses 4Δ < m, nΔ < m², 2m < n. The bound n - 3 - 8√(nΔ) and the remark on its order are
derived by hand. Only the order is right (for regular F); the constant is not optimal. The paper's exact Conjectures 1.2 and 1.3 stay open.

**Search for earlier proofs.** Zenodo, DataCite and the Palomar registry have now been searched too, with nothing found. No outside expert has reviewed this.

## Correction (December 25, 2026): follows from known results

Short deduction from Theorem 1 of G. Kalachev, P. Panteleev, https://arxiv.org/abs/2206.09973 , and the duality in J. Brakensiek, M. Dhar, J. Gao, S. Gopi, M. Larson, https://arxiv.org/abs/2405.00778 . We found no paper that states the result.

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- J. Haslegrave, P. Michaeli, A. Nixon, arXiv:2609.05058 (read: introduction and Section 2).
- Jordán, Liu and Villányi, *Degree Sum Conditions for Graph Rigidity*, arXiv:2510.25689 (as quoted in the source, and search extracts).
- M. Krivelevich, A. Lew, P. Michaeli, *Minimum degree conditions for graph rigidity*, arXiv:2412.14364 (as quoted in the source, and search extracts).
- *Sufficient conditions for bipartite rigidity, symmetric completability and hyperconnectivity of graphs*, arXiv:2511.00298 (parts read; its theorems are minimum-degree and connectivity conditions, not this result).
