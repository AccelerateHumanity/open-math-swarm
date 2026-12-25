# Bipartite nilpotent graphs of finite-dimensional Lie algebras

**Source.** D. Towers, I. Gutierrez, L. Fernandez, *The nilpotent graph of a finite-dimensional Lie algebra*, arXiv:2506.19758v1, third question at the end of Section 6:

> Is the nilpotent graph of a finite-dimensional Lie algebra L over F_q bipartite if and only if L is isomorphic to t(2,F_2)?

**Definitions (from the paper).** nil(L) = {x : <x,y> is nilpotent for all y in L}. For L finite-dimensional and non-nilpotent, the graph Γ(L) has vertex set L \ nil(L); distinct x, y are adjacent iff the subalgebra <x,y> is nilpotent. t(2,F) is the algebra of upper triangular 2x2 matrices. "Bipartite" means 2-colourable, as usual.

**Verdict: the answer is no.** "If" is true (the paper: Γ(t(2,F_2)) = 3K_2). "Only if" is false, already over F_2 and with a graph that has edges. The negative answer is checked in Lean (`solution.lean`). Sections 2 and 3 (hand proof and computation) are additional and are not formalized.

## 1. Counterexamples

Notation: r_2(F) is the algebra with basis x, y and [x,y] = y; K = F_2^3 with the cross product (basis a, b, c; [a,b]=c, [b,c]=a, [c,a]=b).

| L | field | dim | Γ(L) |
|---|---|---|---|
| r_2(F_2) | F_2 | 2 | 3 isolated vertices |
| r_2(F_3) | F_3 | 2 | 4 K_2 |
| K | F_2 | 3 | 7 isolated vertices |
| sl_2(F_3) | F_3 | 3 | 13 K_2 |
| **K ⊕ F_2** | F_2 | 4 | **7 K_2** |

None is isomorphic to t(2,F_2), which has 8 elements, dimension 3 and one-dimensional derived algebra.

**Main witness W = K ⊕ F_2 (formalized).** Write elements as (v,z), with [(v,z),(v',z')] = (v×v', 0).

*Claim: <X,Y> is nilpotent iff [X,Y] = 0.* If [X,Y] = 0, then <X,Y> is abelian. Suppose v×v' ≠ 0, and let S be the projection of <X,Y> to K. S contains v, v', which are independent. If S = K, then S = [S,S] is not nilpotent. Otherwise S is the plane spanned by v and v', and [S,S] contains v×v' ≠ 0. A 2-dimensional non-abelian algebra is not nilpotent. A quotient of a nilpotent algebra is nilpotent, so <X,Y> is not nilpotent.

Over F_2, v×v' = 0 iff v = 0, v' = 0 or v = v'. Hence nil(W) = {(0,z)}, there are 14 vertices, and (v,z) is adjacent exactly to (v,z+1). So Γ(W) = 7 K_2, and z is a proper 2-colouring. W has 16 elements and t(2,F_2) has 8.

**r_2(F_3).** Two independent elements span the non-nilpotent algebra, so x ≠ 0 is adjacent exactly to 2x. For r_2(F_2) the same argument gives no edges.

**sl_2(F_3).** This is so_3(F_3), that is, F_3^3 with the cross product. As above, two independent elements never generate a nilpotent algebra, so again x is adjacent exactly to 2x.

## 2. Necessary conditions, and the complete list of solvable examples

Let L be non-nilpotent over F_q with Γ(L) bipartite; only "no triangle" is used. For x in L let E_L(x) be the Fitting null component of ad x, which is a subalgebra, and let E be the intersection of all E_L(x). E is a nilpotent subalgebra by Engel's theorem, and nil(L) ⊆ E (paper, Lemma 3.3). As L is not nilpotent, E ≠ L.

**Lemma 1.** q ≤ 3. Let U be a nilpotent subalgebra with U ⊄ E.
- If q = 3, then dim U = 1.
- If q = 2, then dim U = 1, or dim U = 2 and dim(U∩E) = 1.

In particular Z(L) = 0 if q = 3, and dim Z(L) ≤ 1 if q = 2.

*Proof.* The elements of U \ E are vertices and are pairwise adjacent, so |U \ E| ≤ 2. With k = dim U and U∩E a proper subspace, q^k − q^(k−1) ≤ |U \ E| ≤ 2. So q = 3 and k = 1, or q = 2 and k ≤ 2. For q = 2, k = 2, the case U∩E = 0 would give 3 elements. Such U exist: take U = Fx with x outside E, so q ≤ 3. For the centre apply this to U = Fx + Z(L), noting Z(L) ⊆ E. ∎

**Theorem 2.** Let L be a solvable non-nilpotent Lie algebra over F_q. Then Γ(L) is bipartite iff L is isomorphic to r_2(F_2), r_2(F_3) or t(2,F_2).

*Proof.* "If" is Section 1 and the paper. Conversely let N be the nilradical. Since L is solvable, C_L(N) ⊆ N. (Otherwise take an ideal A of L with A/N a minimal, hence abelian, ideal of L/N inside (C_L(N)+N)/N. With B = A∩C_L(N) we have A = N+B, [B,B] ⊆ N and [B,[B,B]] = 0. So B is a nilpotent ideal and B ⊆ N, a contradiction.)

*Case N ⊆ E.* Every ad x is nilpotent on N: for x in E because E is nilpotent, and for x outside E because N ⊆ E ⊆ E_L(x). By Engel's theorem N is a nilpotent L-module and L/C_L(N) is nilpotent. So some term of the lower central series lies in C_L(N) ⊆ N, and later terms vanish. Then L is nilpotent, a contradiction.

*Case N ⊄ E.* By Lemma 1, dim N ≤ 2, so N is abelian and C_L(N) = N.
- If dim N = 1, then L/N embeds in gl_1(F_q), so dim L = 2 and L = r_2(F_q) with q in {2,3}.
- If dim N = 2, then q = 2 and N∩E = <e>. Write N = <a,e> and let x be in L \ N. If ad x were nilpotent on N, then N+<x> would be a nilpotent subalgebra of dimension 3 not contained in E, against Lemma 1. So the null component of ad x on N is a proper subspace. It contains e because e is in E, so it equals <e>, and [x,e] = 0. Hence [x,a] = a + βe. If dim L/N ≥ 2, take x, x' independent modulo N. Then x+x' lies outside N and maps a into <e>, so it is nilpotent on N, a contradiction. So dim L = 3. With a' = a+βe we get [x,a'] = a' and e central. This is t(2,F_2) via x = E11, a' = E12, e = I. ∎

So for solvable algebras over F_2, r_2(F_2) is the only exception to the paper's question. All other counterexamples are non-solvable.

## 3. Computer classification in small dimension

All programs build Γ(L) from the definition, on all structure constants considered.

- `enum.cpp` runs over all brackets on F_q^n for (q,n) = (2,2), (3,2), (5,2), (2,3), (3,3), (2,4).
- `f2.cpp` (q = 2, n = 4, 5) and `f3.cpp` (q = 3, n = 4) run over all brackets with [e1,e2] = e3.

The second normalization loses only solvable algebras, which Theorem 2 covers. Suppose n ≥ 3 and [x,y] is always in span(x,y). Then ad x preserves every line of L/<x>, so it is a scalar f(x) there, and [x,y] = f(x)y − f(y)x for independent x, y. Here f is linear and ker f is an abelian ideal of codimension at most 1.

The programs f2 and f3 skip algebras that violate Lemma 1 for abelian U = <x,y>: some x outside E has |C_L(x)| > 4 (q = 2) or > 3 (q = 3).

| q, n | brackets with non-empty bipartite graph | isomorphism classes |
|---|---|---|
| 2, 2 | 3 | r_2(F_2) |
| 3, 2 | 8 | r_2(F_3) |
| 5, 2 | 0 | none |
| 2, 3 | 42 + 28 | t(2,F_2); K |
| 3, 3 | 468 | sl_2(F_3) |
| 2, 4 | 3360 | K ⊕ F_2 |
| 3, 4 | 0 | none |
| 2, 5 | 0 | none |

Each count is a single GL_n(F_q)-orbit, by orbit-stabilizer. |GL_3(F_2)|/|Aut K| = 168/6 = 28. |GL_3(F_3)|/|PGL_2(F_3)| = 11232/24 = 468. |GL_4(F_2)|/6 = 3360, since an automorphism of K ⊕ F_2 preserves K = L' and the centre F_2. The 42 brackets have a one-dimensional derived algebra, hence are solvable, and Theorem 2 applies.

**Result (partly by computer).** The Lie algebras with bipartite nilpotent graph, of dimension at most 5 over F_2 and at most 4 over F_3, are exactly the six algebras r_2(F_2), r_2(F_3), t(2,F_2), K, sl_2(F_3), K ⊕ F_2.

## 4. What remains open

Whether any further non-solvable example exists: dimension at least 6 over F_2, or at least 5 over F_3. For q ≥ 4 there is none, by Lemma 1.

## 5. Lean

`solution.lean` proves `¬ Statement` with witness W, and also `W.exists_adj` (the graph has an edge). `Statement` quantifies over all finite fields F and all finite-dimensional non-nilpotent L over F. "Isomorphic to t(2,F_2)" is stated as a bijection preserving addition and bracket, because L may live over a different field; over F_2 this is ordinary isomorphism. The witness is over F_2, so this choice does not affect the refutation.

Accepted by the checker as `own_arXiv_2506_19758_Questions_end_of_Sect_374e4adb`.

## 6. Prior art and limits of the search

No earlier answer was found by web search, in the trackers available here, or in the text of the later papers arXiv:2511.08290, 2605.09583 and 2612.15622 (searched for "bipartite" and "nilpotent graph", not read in full). The last one cites a journal version of the source, J. Algebr. Comb. 65, 2 (2027), which could not be opened, so its list of questions may differ from the arXiv version. Zenodo, Semantic Scholar and the Palomar registry were blocked, and most GitHub phrase searches were refused by rate limits.

## References

- D. Towers, I. Gutierrez, L. Fernandez, arXiv:2506.19758.
- I. Gutierrez, A. Meza, D. Towers, *Engel graphs of finite-dimensional Lie algebras*, arXiv:2612.15622.
- D. Towers, I. Gutierrez, L. Fernandez, *The solvable graph of a finite-dimensional Lie algebra*, arXiv:2511.08290.
- D. Towers, Y. Zuleta, I. Gutierrez, comaximal graph of a Lie algebra, arXiv:2605.09583.
