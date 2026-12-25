# Problem 6.16 of arXiv:2610.23633, the case m = 2

**Source.** V. Astore, F. Zullo, *On the Length of Maximum Sum-Rank Distance Codes*, arXiv:2610.23633, Problem 6.16.

**Problem 6.16 (as printed).** Let q ≥ 3 and m ≥ 2. Is there an MSRD system of dimension m+1 over F_{q^m} with profile (m,…,m) consisting of q blocks?

The paper's conventions (Def. 2.18, Thm 2.20, Def. 2.21): an [n,k]_{Q/q} system is a tuple (U_1,…,U_t) of F_q-subspaces of F_Q^k with dim U_i = n_i, spanning F_Q^k over F_Q. It is MSRD iff every F_Q-hyperplane H satisfies wt(H) = Σ_i dim_{F_q}(U_i ∩ H) ≤ k−1. The brief describes this correctly.

**Verdict: partial.** The case m = 2 is settled for every q:

> **Theorem.** For m = 2, a system as in Problem 6.16 exists if and only if q = 3.

The case q = 3 is the paper's Theorem 6.18. The new part is that there is **no** such system for q ≥ 4 with m = 2. Every case m ≥ 3, for example (q,m) = (3,3), is still open.

The proof for general q relies on the classical theorem that every flock of the Miquelian inversive plane is linear. Independently, an exhaustive computer search confirms nonexistence for q = 4, 5, 7, 8, 9 without using that theorem.

---

## 1. Reduction to Baer sublines (m = 2, k = 3, Q = q²)

Let U_1,…,U_q be 2-dimensional F_q-subspaces of F_Q^3 that span F_Q^3, with wt(H) ≤ 2 for every line H of PG(2,Q).

1. **No U_i lies in a single F_Q-point.** Suppose U_i ⊆ ⟨u⟩_{F_Q}. Then U_i = ⟨u⟩_{F_Q}, because both have F_q-dimension 2. By spanning, some vector w of some U_j lies outside ⟨u⟩, and j ≠ i. The line H = ⟨u,w⟩ then has wt(H) ≥ 2 + 1. So ℓ_i := ⟨U_i⟩_{F_Q} is a line, and dim(U_i ∩ P) ≤ 1 for every point P.
2. **Each L_{U_i} is a Baer subline B_i of ℓ_i.** Write U_i = span_{F_q}(u,v) with u, v independent over F_Q. Then L_{U_i} = {⟨αu+βv⟩ : (α:β) ∈ PG(1,q)}, which is a Baer subline with q+1 points. Conversely, every Baer subline is L_U for some such U.
3. **Weights.** For a line H: wt_{U_i}(H) = 2 if H = ℓ_i. If H ≠ ℓ_i, then U_i ∩ H ⊆ ℓ_i ∩ H, which is a single point, so wt_{U_i}(H) = |H ∩ B_i| ∈ {0,1}.

So the MSRD condition is equivalent to the following three conditions:
- **(a)** the lines ℓ_i are distinct, and B_j ∩ ℓ_i = ∅ for i ≠ j;
- **(b)** no line contains points of three distinct B_i (by (a) the B_i are pairwise disjoint);
- **(c)** spanning holds automatically, since two distinct lines span the plane.

Write S = ∪ B_i, so |S| = q(q+1) = Q+q.

**Tangent lemma (= Prop. 6.17).** Let X ∈ B_i. By (a), ℓ_i contains no point of S∖B_i. By (b), every other line through X contains at most one point of S∖B_i. So the q²−1 points of S∖B_i lie on q²−1 distinct lines through X. Exactly one line through X is left over, and it meets S only in X: this is the tangent t_X. Distinct points of S have distinct tangents.

## 2. Flocks

The points of PG(1,q²), with the Baer sublines as circles, form the Miquelian inversive plane M(q). A **flock** is a set of q−1 pairwise disjoint circles; the two points they do not cover are its **carriers**.

**Flock theorem.** Every flock of M(q) is linear: Thas (q even) and Orr (q odd), both 1973; a short new proof is attributed to Durante–Siciliano. I know these papers only from search extracts; I did not read them.

In coordinates where the carriers are 0 and ∞, a linear flock is the set of norm circles {z : z^{q+1} = r}, r ∈ F_q^*. Each Baer subline C has a unique Baer involution σ_C: a non-identity collineation of PG(1,Q) fixing C pointwise. For the norm circle above it is z ↦ r/z^q. Its fixed points are exactly C, and it swaps 0 and ∞.

**Consequence used.** In a flock, the Baer involution of each circle swaps the two carriers.

`flock_check.py` verifies by exact cover that for q = 3, 4, 5, 7, 8, 9 the only flock of PG(1,q²) with carriers 0 and ∞ is the norm-circle flock.

## 3. Proof of nonexistence for q ≥ 4

Fix i and X ∈ B_i. Project from X onto the pencil of lines through X, which is a copy of PG(1,Q).

- For j ≠ i we have X ∉ ℓ_j by (a). So the projection π_X : ℓ_j → pencil is a projectivity, and π_X(B_j) is a Baer subline C_j.
- The C_j (j ≠ i) are pairwise disjoint, and by the tangent lemma they cover every line through X except ℓ_i and t_X. So they form a flock with carriers ℓ_i and t_X.
- Let σ_j be the Baer involution of ℓ_j fixing B_j. Then π_X σ_j π_X^{-1} is the Baer involution of C_j, which by the flock theorem swaps the carriers. Hence

  **σ_j(ℓ_i ∩ ℓ_j) = t_X ∩ ℓ_j for every X ∈ B_i and every j ≠ i.** (★)

The left side of (★) does not depend on X. Call it Z_{ij} ∈ ℓ_j. So every tangent t_X with X ∈ B_i passes through all the points Z_{ij}, j ≠ i.

Suppose Z_{ij} ≠ Z_{ik} for some j, k. Then all q+1 tangents at points of B_i equal the line Z_{ij}Z_{ik}, which is impossible because the tangents are distinct. So Z_{ij} = W_i for all j ≠ i, and W_i ∈ ∩_{j≠i} ℓ_j.

Now let q ≥ 4, so there are indices 2, 3 different from 0 and 1. Both W_0 and W_1 lie on ℓ_2 ∩ ℓ_3, which is a single point. So W_0 = W_1 =: W, and W lies on every ℓ_j. In particular ℓ_0 ∩ ℓ_1 = {W}, and

W = W_0 = Z_{01} = σ_1(ℓ_0 ∩ ℓ_1) = σ_1(W).

The fixed points of σ_1 on ℓ_1 are exactly B_1, so W ∈ B_1. But W ∈ ℓ_0, which contradicts (a). ∎

For q = 3 there are only two indices j ≠ i, so the lines need not be concurrent. This matches Remark 6.19 of the paper (the three lines are not concurrent).

**Sanity check of (★).** `lemma_check.py` takes the q = 3 solution found by the search, computes every tangent and every σ_j directly, and confirms (★) for all X and j.

## 4. Independent computer verification (q ≤ 9)

`search2.cpp` (and the older `search.cpp`) enumerate all Baer sublines of PG(2,q²), whose count matches q(q²+1)(Q²+Q+1). The search then:
- fixes B_0 = {(1,λ,0)} ∪ {(0,1,0)}, which is allowed because PGL(3,Q) is transitive on sublines;
- takes B_1 up to the stabiliser of B_0 in PΓL(3,Q), with orbits computed by union–find from explicit generators that are checked to fix B_0;
- backtracks over all further sublines using conditions (a) and (b).

| q | Baer sublines | B_1 orbits | max compatible family | q-block systems |
|---|---|---|---|---|
| 3 | 2730 | 1 | 3 | 1 (Thm 6.18) |
| 4 | 18564 | 1 | 3 | 0 |
| 5 | 84630 | 1 | 4 | 0 |
| 7 | 857850 | 1 | 6 | 0 |
| 8 | 2163720 | 1 | 7 | 0 |
| 9 | 4902534 | 1 | 8 | 0 |

For q = 4 and q = 5 I also reran the search with the symmetry reduction switched off (every B_1 tried): it found 0 systems again. For q = 3 the system is unique up to equivalence. For q ≥ 4 the maximum is exactly q−1, which linearized Reed–Solomon codes attain.

Outputs are in `out_q*.txt`. To run: `g++ -O2 -o search2 search2.cpp; ./search2 p e 1`, where Q = p^e.

## 5. What remains open or uncertain

- **m ≥ 3** is untouched; the first open case is (q,m) = (3,3). For m ≥ 3 the projection in Prop. 6.17 gives a partition of PG(1,q^m) minus 2 points into q−1 maximum scattered linear sets. An analogue of the flock theorem would be needed to extend the argument.
- **The flock theorem is cited, not reproved.** For q ≤ 9 it is checked by computer, and for those q the whole result is also verified by the direct search.
- **Lean:** `draft.lean` states the q ≥ 4, m = 2 nonexistence (it compiles, proof is `sorry`). Formalising it would need Baer sublines and the flock theorem, neither of which is in Mathlib.

## References

- arXiv:2610.23633, Sections 2, 3 and 6 (read).
- J. A. Thas, *Flocks of finite egglike inversive planes*, in: Finite Geometric Structures and their Applications (Bressanone 1972), Cremonese, 1973 — flock theorem for q even (not read).
- W. F. Orr, PhD thesis, University of Wisconsin, 1973 — flock theorem for q odd (not read).
- N. Durante, A. Siciliano — short proof of the flock theorem (seen only in a search extract).

**Prior-art search.** The GitHub/tracker lookup found nothing; the GitHub search was partly rate-limited, and Zenodo, Semantic Scholar and Palomar were blocked. Web searches found no follow-up work on Problem 6.16.
