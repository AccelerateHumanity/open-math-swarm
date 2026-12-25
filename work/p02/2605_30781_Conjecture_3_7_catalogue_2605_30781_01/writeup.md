# The NF-number of the dumbbell graph is n+m+2

**Source.** B. A. Rather, *The NF-operator and the NF-Numbers of Simplicial Complexes*, arXiv:2605.30781v1, Conjecture 3.7.

**Verdict.** The conjecture is true. A Lean 4 proof (`solution.lean`) was accepted by the project's checker, id `own_arXiv_2605_30781_Conjecture_3_7_c0e57f97`, using only the standard axioms.

## Statement

A complex Δ on V is a family of subsets of V closed under subsets. Its image δ(Δ) consists of the F ⊆ V that contain no facet of Δ. This is the Stanley-Reisner complex of the facet ideal. NF(Δ) is the least q > 0 with δ^q(Δ) isomorphic to Δ. For n, m ≥ 2, B = B_{n,m} is K_n on A = {x_1,…,x_n}, plus K_m on {y_1,…,y_m}, plus the bridge x_1y_1.

**Conjecture 3.7.** NF(B_{n,m}) = n+m+2 for (n,m) ≠ (2,2), and 2 for (2,2).

**The case (2,2).** The paper defines NF by the first return *up to isomorphism*, and says right after the conjecture that B_{2,2} = P_4 has NF-number 1 in that sense. The value 2 is the period on the fixed labelled vertex set. We therefore prove:

* **Theorem.** For n, m ≥ 2 with (n,m) ≠ (2,2), the first return of B_{n,m} is at n+m+2, both up to isomorphism and on the labelled vertex set.
* For (2,2) the labelled period is 2, and the first return up to isomorphism is at 1.

## Proof

Put p = n−1, q = m−1 and assume p+q ≥ 3 (that is, (n,m) ≠ (2,2)).

**Types.** The type of F ⊆ V is (a,b,i,j), where a = [x_1∈F], b = [y_1∈F], i = |F ∩ {x_2,…,x_n}| and j = |F ∩ {y_2,…,y_m}|. It lies in the box Q = [0,1]×[0,1]×[0,p]×[0,q]. Suppose membership in Δ depends only on the type, through a set I ⊆ Q.

* F is a facet of Δ iff its type f is in I and raising any one coordinate of f (inside Q) leaves I. Call such an f *locally maximal*.
* If f ≤ type(F), then F has a subset of type f.

Hence δ(Δ) is described by I' = {x ∈ Q : no locally maximal f of I satisfies f ≤ x}.

**The iterates.** Write s = i+j. Then δ^t(B) is described by the following sets.

* t = 0: a+b+i+j ≤ 2, with aj = 0, bi = 0 and ij = 0.
* t = 1: i, j ≤ 1 and a+b ≤ 1, with ai = 0 and bj = 0.
* t = 2: b=j=0, or a=i=0, or i=j=0.
* t = 3: a+b ≤ 1, not (b=1 and j=q), not (a=1 and i=p).
* t = 4:
  * ab=11: s ≤ p+q−2
  * ab=01: i<p or j≤q−2
  * ab=10: j<q or i≤p−2
  * ab=00: (i,j) ≠ (p,q)
* 5 ≤ t ≤ n+m+1: the set J_r with r = n+m+2−t, so 1 ≤ r ≤ p+q−1, where J_r is
  * ab=11: s ≤ r−2
  * ab=01: (s ≤ r, or i=0 and j ≤ r+1), and not (j=q and s=r)
  * ab=10: (s ≤ r, or j=0 and i ≤ r+1), and not (i=p and s=r)
  * ab=00: s ≤ r+1, or (i=0 and j ≤ r+2), or (j=0 and i ≤ r+2)
* t = n+m+2: the set of t = 0 again.

**Checking one step I → I'.** Two things are needed: (H1) no x ∈ I' lies above a locally maximal f of I, and (H2) every x ∈ Q∖I' lies above one. Both are linear arithmetic over the integers. H1 follows by substituting the formulas, separately for each value of (a,b) and (a',b'). For H2 the locally maximal f ≤ x are given here; cases obtained by swapping (a,i,p) with (b,j,q) are omitted.

* 0→1: (0,0,2,0) if i ≥ 2; (1,1,0,0) if a=b=1; (1,0,1,0) if a=1, i≥1.
* 1→2: (0,0,1,1) if i,j ≥ 1; (0,1,1,0) if b=1, i≥1.
* 2→3: (1,1,0,0); (0,1,0,q) if b=1, j=q.
* 3→4: (0,0,p,q); (0,1,p,q−1) if b=1, i=p, j≥q−1.
* 4→J_{p+q−1}: for ab=11 any (1,1,i',j') ≤ x with i'+j' = p+q−2; for ab=01, (0,1,p−1,q). No x with ab=00 is outside J_{p+q−1}.
* J_{r+1}→J_r (1 ≤ r ≤ p+q−2):
  * ab=11 (s ≥ r−1): any (1,1,i',j') ≤ x with i'+j' = r−1.
  * ab=01:
    * j=q and s=r: x itself.
    * otherwise i=0 (so j≥r+2): (0,1,0,r+2).
    * otherwise j=q and s=r+1: (0,1,i−1,q).
    * otherwise (0,1,i',j') ≤ x with i'≥1, j'<q, i'+j'=r+1.
  * ab=00:
    * i=0: (0,0,0,r+3).
    * j=0: (0,0,r+3,0).
    * otherwise (0,0,i',j') ≤ x with i',j'≥1 and i'+j'=r+2.
* J_1→(t=0): (0,0,1,1) if i,j≥1; (0,1,1,0) if b=1, i≥1; otherwise (0,1,0,2) if b=1; otherwise (0,0,0,3) (then j≥3).

So δ^{n+m+2}(B) = B as labelled complexes. This gives NF(B) ≤ n+m+2.

**No earlier return.** An isomorphism preserves sizes of faces, and every face of B has at most 2 vertices.

* t = 1. In the t = 1 description every 2-element face has one vertex in A and one in B, so the complex is a bipartite graph. B has a triangle, since max(n,m) ≥ 3. So δ(B) is not isomorphic to B.
* 2 ≤ t ≤ n+m+1. The complex δ^t(B) has a face with at least 3 vertices, of the following type:
  * t=2: (1,0,2,0) if n≥3, otherwise (0,1,0,2).
  * t=3: (0,0,p,q).
  * t=4: (0,1,p−1,q).
  * t≥5, n≥3: (1,0,2,0), or (1,0,1,1) if r=p=2.
  * t≥5, n=2 (so m≥3): (0,1,0,2), or (0,1,1,1) if r=q=2.

**The case (2,2).** For p=q=1 the first two steps hold unchanged, and the t=2 set equals the t=0 set, while the t=1 set differs from it. So the labelled period is 2. Moreover δ(P_4) is again a path on four vertices, so the first return up to isomorphism is at 1. ∎

## A remark on Proposition 3.8 of the paper

The paper excludes k = 1 by comparing edge counts: nm−1 against C(n,2)+C(m,2)+1. These are equal whenever (n−m)² = n+m−4, for example at (3,2) (both 5) and (5,3) (both 14). The conclusion is still right; the triangle argument above covers every case.

## Verification

* `solution.lean` contains the definitions, the statement and the whole proof. It also proves that
  * the combinatorial definition of δ agrees with the definition by monomial ideals over any field (`mem_nfOperator_iff_ideal`);
  * the facets of the dumbbell complex are its edges (`facet_dumbbell_iff`);
  * the labelled period is n+m+2 (`labelled_general`);
  * the unlabelled value at (2,2) is 1 (`nfNumber_two_two`).
* `verify.py` (run with argument 9) compares the closed forms with direct iteration in Q for all n, m ≤ 10. Separately, it runs brute force on all subsets for 2 ≤ n ≤ m ≤ 7 with n+m ≤ 11. The labelled return and the first return of an isomorphism invariant are both at n+m+2 in each case except (2,2).
* `orbit.py` prints the facets of the iterates.

## What remains uncertain

* **Reading of the exceptional case.** The formal statement uses the labelled period for (2,2), as explained above.
* **Prior art.** Web searches and a GitHub search found no earlier proof. They found one open issue announcing an attempt (the-omega-institute/trureturing, issue 29013). Its text could not be opened, only its title and status; a search of that repository's current files found no mention of the paper. Zenodo, Semantic Scholar and the Palomar registry were not reachable, so they were not searched.

## References

1. B. A. Rather, arXiv:2605.30781v1 (2026).
2. T. Hibi, H. Mahmood, *The NF-Number of a Simplicial Complex*, arXiv:2005.01247; Algebra Colloquium (2022). Seen only through citations and search extracts.
