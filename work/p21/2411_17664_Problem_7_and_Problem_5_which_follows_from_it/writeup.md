# Complex selfadjoint operators whose square is degenerate: Problems 7 and 5 of arXiv:2411.17664

**Source.** C. Benhida, P. Budzyński, *On complex symmetric weighted shifts*, arXiv:2411.17664, Problems 5 and 7. Problem 7 is repeated as open in P. Budzyński, *On complex symmetric weighted shifts. II*, arXiv:2503.10583.

**Definitions.** H is a complex separable Hilbert space. A conjugation is an antilinear C with C²=I and ⟨Cf,Cg⟩=⟨g,f⟩. A densely defined T is complex selfadjoint if T=CT*C for some conjugation C, and complex symmetric if T⊆CT*C.

- **Problem 7.** Does there exist a complex selfadjoint (or complex symmetric) T such that the domain of T² is trivial?
- **Problem 5.** Does there exist a complex selfadjoint T such that T² is not complex selfadjoint (with T² being closed)?

**Verdict.** Yes to both. For Problem 5 the example has T² closed *and densely defined*, so the failure is not only that T² has no adjoint. Both answers are in one Lean statement, `solution.lean`, accepted by the project checker as `own_arXiv_2411_17664_Problem_7_and_Problem_3d9c234d` (axioms: propext, Classical.choice, Quot.sound).

## Short route to Problem 7 from the literature

Let A be closed and densely defined with D(A²)=D(A*²)={0} (Dehimi–Mortad, arXiv:1808.09523, Theorem 2.2, which uses a pair of operators from Kosaki, Kyushu J. Math. 60 (2006)). For any conjugation J put T=A⊕JA*J and C(f,g)=(Jg,Jf). Then CT*C=T and D(T²)=D(A²)⊕J D(A*²)={0}. Then T² is trivially closed and not densely defined, which already answers Problem 5 as literally printed. We did not check Kosaki's paper. The proof below does not use it.

## The four-block operator

K=ℓ²(ℕ), x̄ is the coordinatewise conjugate, and [x,y]=Σxᵢyᵢ. Let A,B,D,E be bounded operators on K given by real symmetric matrices (so [Xx,y]=[x,Xy]), with D and E injective. On K⁴ let T have the graph

    G = {(a,b) : a₂ = D b₀,  b₁ = D a₃,  b₂ = A a₀ + B b₃,  a₁ = −B a₀ + E b₃}.

If a=0 then b₀=0, b₁=0, b₃=0, b₂=0, so T is an operator.

**Lemma 1.** T is C-selfadjoint for C(a₀,a₁,a₂,a₃)=(ā₂,ā₃,ā₀,ā₁).

*Proof.* C is a conjugation. Put {a,x}=⟨Ca,x⟩=[a₂,x₀]+[a₃,x₁]+[a₀,x₂]+[a₁,x₃]. The claim is that (a,b)∈G iff {a,t}={b,x} for all (x,t)∈G.
G consists of the pairs x=(r,−Br+Es,Dp,q), t=(p,Dq,Ar+Bs,s) with p,q,r,s∈K arbitrary. Hence the condition reads

    [a₂,p]+[a₃,Dq]+[a₀,Ar+Bs]+[a₁,s] = [b₂,r]+[b₃,−Br+Es]+[b₀,Dp]+[b₁,q].

Varying p, q, r, s separately gives a₂=Db₀, b₁=Da₃, Aa₀=b₂−Bb₃ and Ba₀+a₁=Eb₃, which are the equations of G.
D(T) is dense: if a⊥D(T), then (0,Ca) satisfies the condition, so (0,Ca)∈G and a=0. Finally (a,b) lies in the graph of CT*C iff ⟨Cb,x⟩=⟨Ca,Tx⟩ for all x∈D(T), which is the condition above. ∎

## Problem 7

**Matrices.** Give each j∈ℕ infinitely many children of type 0 and of type 1: the children of type t∈{0,1} are w=pair(j,2m+t)+1, m≥0, with pair the Cantor-type pairing ℕ²→ℕ. Each w has at most one parent and one type, and w>j. Let A (B) be the symmetric matrix with entries 4^{-w} at (w,j) and (j,w) for each edge of type 0 (type 1) with child w and parent j. Let D=diag(4^{-i}) and E=A.

**Lemma 2.** If Ax+By=Dz with x,y,z∈K, then x=y=0.

*Proof.* Fix v and let w be a type-0 child of v. Row w of B has entries only at children u>w of w, and row w of A has in addition the entry 4^{-w} at v. All entries at u>w are at most 4^{-u}, and Σ_{u>w}4^{-u}≤4^{-w}. With S_w=sup_{u>w}max(|x_u|,|y_u|), row w of the equation gives 4^{-w}|x_v| ≤ 4^{-w}|z_w|+2·4^{-w}S_w. Hence |x_v|≤|z_w|+2S_w, which tends to 0 along the infinitely many children w. So x=0. Type-1 children give y=0. ∎

In particular A is injective. Let (a,b),(b,c)∈G. The third equation for (a,b) and the first for (b,c) give Aa₀+Bb₃=Dc₀, so a₀=b₃=0. The second for (a,b) and the fourth for (b,c) give −Bb₀+Ac₃=Da₃, so b₀=c₃=0 by Lemma 2 applied to (c₃,−b₀), and then Da₃=0, a₃=0. Then a₁=0 and a₂=0. So D(T²)={0}, and T is complex selfadjoint by Lemma 1. ∎

## Problem 5 with T² closed and densely defined

**Matrices.** Let b_k=4^{-k}/8, let B be the weighted path Laplacian
(By)₀=b₀(y₀−y₁), (By)_k=b_k(y_k−y_{k+1})−b_{k−1}(y_{k−1}−y_k), and let D=E=diag(16^{-k}), A=B².

**Lemma 3.** Suppose By=Dz with y,z∈K. Then (i) Σ16^{-k}z_k=0 and (ii) ‖y‖≤2‖z‖. In particular B is injective.

*Proof.* Summing rows 0..k gives Σ_{i≤k}16^{-i}z_i=b_k(y_k−y_{k+1})→0, which is (i). So |b_k(y_k−y_{k+1})|=|Σ_{i>k}16^{-i}z_i|≤16^{-k}‖z‖/15, hence |y_k−y_{k+1}|≤4^{-k}‖z‖. Since y_k→0, |y_k|≤(4/3)4^{-k}‖z‖, and (ii) follows. ∎

Eliminating the middle vector, (a,c) is in the graph of T² iff there are b₀,b₃∈K with

    a₂=Db₀,  a₁=−Ba₀+Db₃,  B(Ba₀+b₃)=Dc₀,  c₁=Db₃,  c₂=B²b₀+Bc₃,  Bb₀=D(c₃−a₃).

- **Closed.** If (aⁿ,cⁿ) converges, Lemma 3(ii) applied to differences shows that b₀ⁿ and Ba₀ⁿ+b₃ⁿ are Cauchy, so b₀ⁿ and b₃ⁿ converge and the equations pass to the limit.
- **Densely defined.** Let v⊥D(T²). Be_k is finitely supported, so Be_k∈ran D. Taking (a₀,b₃,b₀,a₃)=(0,e_k,0,0), (0,0,e_k,0), (0,0,0,x) gives Dv₁=0, Dv₂=0, v₃=0, so v₁=v₂=0. Taking (x,−Bx,0,0) then gives v₀=0.
- **Injective.** If c=0, then b₃=0, B²b₀=0 so b₀=0, B²a₀=0 so a₀=0, Da₃=0 so a₃=0, and a₁=a₂=0.
- **Range not dense.** By Lemma 3(i), c₀⊥d:=(16^{-k})_k for every c∈ran T². So δ=(d,0,0,0)≠0 is orthogonal to ran T².

Suppose T²=C'(T²)*C' for some conjugation C'. Since δ⊥ran T², (T²)*δ=0, hence T²C'δ=0, and injectivity gives C'δ=0, δ=0, a contradiction. So T² is not complex selfadjoint for any conjugation, while T is complex selfadjoint by Lemma 1. ∎

## Verification

`solution.lean` contains the full proof. `Statement` is `Problem7 ∧ Problem5`, for a nonzero separable complex Hilbert space, with Mathlib's `LinearPMap.adjoint`; `sq T` has domain {x∈D(T) : Tx∈D(T)}. No numerical computation is used.

## What remains uncertain

- Novelty. The GitHub lookup and web searches found no earlier solution. Zenodo, the Palomar registry, and the Semantic Scholar citation list could not be opened, and one GitHub search phrase was rate-limited. One search hit, facebookresearch/atlas-lean PR 51841 ("Characterize finite weighted shifts admitting a complex symmetric basis"), could not be opened; its title concerns finite shifts, for which these domain questions do not arise.
- The operators are not weighted shifts on directed trees, the class suggested in arXiv:2503.10583. Whether such a shift can do this is not addressed. Problem 6 is not addressed either.

## References

1. C. Benhida, P. Budzyński, arXiv:2411.17664.
2. P. Budzyński, arXiv:2503.10583.
3. S. Dehimi, M. H. Mortad, *Chernoff like counterexamples related to unbounded operators*, arXiv:1808.09523.
4. H. Kosaki, *On intersections of domains of unbounded positive operators*, Kyushu J. Math. 60 (2006) 3–25 (cited through [3], not opened).
