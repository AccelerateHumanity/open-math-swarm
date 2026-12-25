# Lin–Pierson, arXiv:2511.08665, Question 4.3.6: the answer is YES for n = 8, 9, 10, 11

## Source
S. Y. Lin and L. Pierson, *Distinguishability and linear independence for H-chromatic symmetric functions*,
arXiv:2511.08665 (v1), §4.3, Question 4.3.6:

> Does there exist a choice of n-vertex graphs G and {H_λ | λ ⊢ n} such that the X_G^{H_λ}'s span Λ^n for n = 8 through 11?

## Definitions (as in the paper)
Graphs are finite, and each vertex may carry one loop. A homomorphism f : G → H sends adjacent vertices to adjacent
vertices, so two adjacent vertices can share an image only if that image has a loop. The *type* of f is the partition
of n = |V(G)| formed by the nonzero fibre sizes. Following Eagles et al.,
X_G^H = Σ_λ d_λ(G,H) m_λ^{|V(H)|}. Here d_λ counts the homomorphisms of type λ, and m_λ^N = c_{λ,N} m_λ with
c_{λ,N} = r_1(λ)! r_2(λ)! ⋯ (N − ℓ(λ))!. This is the number of bijective labellings φ : V(H) → [N] that turn a fixed
type-λ map into the monomial x^λ.

## Which reading is meant
The question says "n-vertex graphs G and {H_λ}". There are two ways to read this:

* **(P) the paper's reading:** G has n vertices, and the H_λ are arbitrary finite looped graphs.
* **(S) the strict reading:** every H_λ also has exactly n vertices.

**The paper's own examples use (P).** In Examples 4.3.2–4.3.5 (n = 4, …, 7), G always has an isolated vertex. For
example, at n = 4, G = P_3 ⊔ K_1, and H_4 is a single looped vertex. Under (S) these examples would be impossible:

* If |V(H)| = N ≥ n and v is an isolated vertex of G, then the labelling polynomial in N variables factors as
  (x_1 + ⋯ + x_N) times the polynomial for G − v.
* Restriction to N ≥ n variables is injective on Λ^{≤ n}. Hence X_G^H = p_1 X_{G−v}^H in Λ.
* So all such X_G^H lie in p_1 Λ^{n−1}. That space has dimension p(n−1) < p(n), so it is not all of Λ^n.

A numerical check agrees. The paper's n = 4 family has coefficient matrix of rank 5 = p(4). After padding every H_λ
with isolated vertices to 4 vertices, the rank drops to 3. So (P) is the intended reading, and we answer (P).

## Result
**Theorem.** For each n ∈ {8, 9, 10, 11} there are an n-vertex loopless graph G and looped graphs H_λ (λ ⊢ n), each
with at most n vertices, such that the X_G^{H_λ} form a basis of Λ^n_ℚ.

The explicit G (edges on vertices 0..n−1; unlisted vertices are isolated) are:

| n | G |
|---|---|
| 8 | 0-1 1-2 1-3 0-5 3-6 |
| 9 | 0-2 0-3 0-4 0-5 0-6 0-7 1-7 |
| 10 | 0-2 1-3 0-4 2-5 1-6 0-7 2-8 |
| 11 | 1-6 1-8 1-9 2-5 3-7 3-9 |

The p(n) graphs H_λ (22, 30, 42, 56 of them) are listed in `certificate.txt` and `certificate.json`.

**Why the block structure works.** Order the H's by their number of vertices k and the partitions by their length ℓ.
Then:

* H with k vertices only has homomorphisms of type ℓ ≤ k, so the matrix is block triangular.
* For each k there are exactly as many H's as there are partitions of length k.
* On a diagonal block, c_{λ,k} = r(λ)! · 0! is only a column scaling.

### Verification
Each check was done by two independent programs:

1. `verify.cpp` enumerates every homomorphism by plain backtracking. It forms the matrix (d_λ(G, H_μ)) and computes
   its rank modulo 10^9+7 and modulo 998244353. Both ranks are full for every case. By the block-triangular structure
   just described, this already gives nonsingular diagonal blocks.
2. `exact_check.py` counts homomorphisms by type with a component-wise occupancy dynamic program. It was self-tested
   against brute force on 200 random small cases. It then forms the **actual coefficient matrix**
   [m_λ] X_G^{H_μ} = d_λ · c_{λ,|V(H_μ)|} with exact integers and computes its rank over ℚ by fraction-free elimination.

Output of `python3 exact_check.py certificate.txt`:

```
n=8  |P(n)|=22 rows=22 |V(H)| in [8,8]  rank over Q = 22   (strict reading, G = K2 + K_{3,3})
n=9  |P(n)|=30 rows=30 |V(H)| in [9,9]  rank over Q = 30   (strict reading, G = K2 + K_{3,4})
n=8  |P(n)|=22 rows=22 |V(H)| in [1,8]  rank over Q = 22
n=9  |P(n)|=30 rows=30 |V(H)| in [1,9]  rank over Q = 30
n=10 |P(n)|=42 rows=42 |V(H)| in [1,10] rank over Q = 42
n=11 |P(n)|=56 rows=56 |V(H)| in [1,11] rank over Q = 56
```

`check_ranks.py` is the search program that produced the certificate (written by an earlier agent on this task).

## The strict reading (S), for completeness
* n = 8, 9: the answer is YES. The certificate above has every H_λ with exactly n vertices and
  G = K_2 ⊔ K_{3,n−5}. The same answer was obtained independently in the repository named below.
* n ≥ 10: the answer is NO.
  * If G has an isolated vertex, the p_1 argument above applies.
  * Otherwise every vertex of G has a neighbour (a looped vertex counts as its own neighbour). Then the length-2 part π_2(X_G^H) is (N−2)! times a combination of the
    contributions of 2-vertex induced subgraphs of H onto which G maps surjectively. There are only 4 such
    isomorphism types: an edge with 0, 1 or 2 loops, or two nonadjacent looped vertices.
  * So these projections span at most 4 dimensions, while there are ⌊n/2⌋ ≥ 5 partitions of length 2.

  I checked this argument by hand. It is the obstruction given in the-omega-institute/trureturing.

## Prior art
* The-omega-institute/trureturing, PR #45752 (merged 2026-12-19, issue #45722), file
  `Problems/lin-pierson-2025-fixed-source-h-chromatic-bases.md`. It answers the question under the strict reading (S):
  yes for n = 8, 9 and no for n ≥ 10, with a Lean development we did not inspect.
  * Under (P), their n = 8, 9 result already gives the answer yes.
  * The n = 10, 11 cases under (P), where the answer is **yes**, are, as far as we found, new.
  * Their "no" for n = 10, 11 does not contradict ours. It concerns n-vertex targets only, a restriction the paper's
    own examples do not obey.
* No other source was found. The lookup covered GitHub (partly rate-limited) and web search. Zenodo, Semantic Scholar
  and the Palomar registry could not be reached.

## Remaining uncertainty
* The interpretation question discussed above. We consider it settled by the paper's examples.
* None for the paper's reading (P): it is proved in Lean (next section). The strict reading (S) and the prior-art
  notes above are not part of the Lean file.

## Lean proof (accepted by the checker)
`solution.lean` proves `Swarm.Statement`, id `own_arXiv_2511_08665_Question_4_3_6_50786b3a`, with only the axioms
`propext`, `Classical.choice`, `Quot.sound`. (`solution_v1.lean`, id ending `cfbb013d`, is an earlier accepted version
with another certificate for n = 11 and without the sanity theorem `hcsf_truncate`.)

**Statement.** For each n = 8, ..., 11 there are a simple graph G on n vertices and finite looped graphs H_λ (λ ⊢ n), of
any size, such that the span of the X_G^{H_λ} equals Λ^n. Here Λ^n is the space of formal power series over ℚ in
countably many variables that are homogeneous of degree n and invariant under permutations of the variables. X_G^H is
defined as in the paper: the sum over bijective labellings φ and homomorphisms f of ∏ x_{φ(f(v))}, written in the
monomial basis in |V(H)| variables and then extended. `hcsf_truncate` checks the definition: setting x_i = 0 for
i ≥ |V(H)| gives back the labelling polynomial.

**Certificate.** The Lean proof uses other graphs than the table above, chosen so that few homomorphisms have to be
enumerated. H_λ has exactly ℓ(λ) vertices.

| n | edges of G (other vertices isolated) |
|---|---|
| 8 | 0-1 1-2 0-3 2-3 0-4 5-6 |
| 9 | 0-1 1-2 0-3 2-3 0-4 2-4 1-5 6-7 |
| 10 | 0-1 0-2 1-3 2-3 0-4 3-4 1-5 4-5 2-6 7-8 |
| 11 | 0-1 0-2 1-3 2-3 0-4 3-4 1-5 4-5 0-6 2-7 6-7 8-9 |

The H_λ are in the definitions `Bn_k` of `solution.lean`: entry M encodes the adjacency matrix, with a ~ b iff bit
16a + b of M is 1. The search program and its output are in `lean_certificate/`.

**Proof.**
1. [m_λ] X_G^H = d_λ(G,H) · s, where s > 0 is the order of the stabiliser of (λ, 0, ..., 0) in S_N (`coeff_labelPoly`).
2. The m_λ span Λ^n (`Lam_le`), and d_λ(G,H) = 0 if ℓ(λ) > |V(H)|. By induction on k = ℓ(λ), it is enough that for each
   k the matrix (d_λ(G,H_μ)) with ℓ(λ) = ℓ(μ) = k is invertible (`span_of_blocks`).
3. Homomorphisms of type λ with ℓ(λ) = |V(H)| are surjective. A backtracking program `run`, proved correct in
   `run_eq_ofDigits`, counts them by type.
4. The kernel evaluates `run` for all 150 graphs and checks explicit integer matrices A with A·D = δ·I, δ ≠ 0
   (`decide +kernel`, no `native_decide`).
