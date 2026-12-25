# Conjecture 6.1 of arXiv:2609.26752: proof

**Source.** M. Batavia, O. Javadekar, M. Kumar, *The Betti numbers and Golodness of numerical semigroup rings of Sally type*, arXiv:2609.26752v1 (22 Sep 2026), Conjecture 6.1 (Section 6). It strengthens Conjecture 6.4 of Goel, Şahin, Singh, Srinivasan, arXiv:2512.10812.

**Statement (checked against the PDF, p. 26).** Let 4 ≤ n < m−1 and S = Γ_m(n,n+1) = ⟨{m,…,2m−1} \ {m+n, m+n+1}⟩. Let K be a field, Q = K[x_s : s a minimal generator of S] (m−2 variables) and I_S the kernel of x_s ↦ t^s. Then β_0(Q/I_S) = 1 and for d ≥ 1

  β_d = d·C(m−2,d+1) − 2·C(m−3,d−1) + (n−1)·C(m−n,d−n+2) − (n−3)·C(m−n−1,d−n+1)

(C(a,b) = 0 for b < 0 or b > a). The scout's brief has the statement right.

**Verdict: proved for every field K, so the Betti numbers do not depend on the characteristic.** The proof is short and does not use the paper's Apéry-resolution method.

**Prior art.** I found no later solution. Sources used: cloud/prior.py (trackers, and GitHub, which was partly rate-limited; Zenodo, Palomar and Semantic Scholar are blocked here) and two web searches. They returned only the source paper, 2512.10812, 2507.11738 and 2512.18136, and none of these proves the conjecture.

---

## Proof

Throughout, A := {1,…,m−1} \ {n, n+1}. The minimal generators of S are m and m+i for i ∈ A. Every one of them lies in [m, 2m−1], so none is a sum of two others. Hence e(S) = m−2.

### Step 1: reduce to the Apéry quotient
x_m ↦ t^m is a nonzerodivisor on the domain R = K[S], and x_m is a variable of Q. So a minimal (S-graded) free resolution of R over Q, reduced mod x_m, is a minimal free resolution of R/t^mR over Q' := Q/(x_m) = K[x_i : i ∈ A], a ring with m−3 variables. Hence β_d^Q(R) = β_d^{Q'}(R/t^mR).

R/t^mR has K-basis t^a, a ∈ Ap(S,m), with t^a t^b = t^{a+b} if a+b ∈ Ap and 0 otherwise. The elements of S below 2m are 0, m and m+i for i ∈ A. Every integer ≥ 2m lies in S: 2m+j = m+(m+j) for j ∈ A∪{0}, 2m+n = (m+1)+(m+n−1) and 2m+n+1 = (m+2)+(m+n−1), where n−1, 2 ∈ A because n ≥ 4. Hence

  Ap(S,m) = {0} ∪ {m+i : i ∈ A} ∪ {2m+n, 2m+n+1}.

For i, j ∈ A the element 2m+i+j is in Ap iff m+i+j ∉ S, that is iff i+j ∈ {n, n+1}. (If i+j ∈ A then m+i+j ∈ S. If i+j ≥ m then m+i+j ≥ 2m.) Every product of three elements of degree ≥ m lands in m+S. So R/t^mR is the standard graded algebra 𝒜 = Q'/J with
𝒜_0 = K, 𝒜_1 = V := ⟨x_i : i ∈ A⟩, 𝒜_2 = K u ⊕ K v (u = t^{2m+n}, v = t^{2m+n+1}), 𝒜_3 = 0, and

  x_i x_j = u if i+j = n,  v if i+j = n+1,  0 otherwise.

The total Betti numbers do not depend on which of the compatible gradings is used. So β_d = dim Tor_d^{Q'}(𝒜,K) = Σ_j dim H_d(x;𝒜)_j (Koszul homology). Write e = m−3 = dim V.

### Step 2: two strands
In internal degree j, the Koszul complex is ∧^jV⊗𝒜_0 → ∧^{j−1}V⊗𝒜_1 → ∧^{j−2}V⊗𝒜_2 → 0. The first map is injective for j ≥ 1. So for d ≥ 1 only β_{d,d+1} and β_{d,d+2} can be nonzero, and

  β_{p,p+2} = dim coker( ∂ : ∧^{p+1}V⊗V → ∧^pV⊗𝒜_2 ).

The Hilbert series gives Σ_p (−1)^p (β_{p,p+1}t^{p+1} + β_{p,p+2}t^{p+2}) = (1+et+2t²)(1−t)^e − 1. So the β_{p,p+1} are determined by the β_{p,p+2}.

### Step 3: the cokernel as a solution space
∂(ω⊗x_j) = ι_{f_j}ω ⊗ u + ι_{g_j}ω ⊗ v. Here f_j = Σ_i [i+j=n] ξ_i and g_j = Σ_i [i+j=n+1] ξ_i lie in V^* (ξ is the dual basis), and ι is contraction. Using ⟨α, ι_fω⟩ = ±⟨f∧α, ω⟩, with a sign that depends only on the degrees, we get

  β_{p,p+2} = dim { (α,β) ∈ (∧^p V^*)² : f_j∧α + g_j∧β = 0 for all j ∈ A }.

For j ∈ [1,n−1] we have f_j = ξ_{n−j}, and g_j = ξ_{n+1−j} if j ≥ 2, g_1 = 0. For j ≥ n+2, f_j = g_j = 0. Put N = n−1, w_k = ξ_k (1 ≤ k ≤ N), W_1 = ⟨w_1,…,w_N⟩, W_0 = ⟨ξ_i : n+2 ≤ i ≤ m−1⟩ (dimension k := m−n−2 ≥ 0, which is where n < m−1 is used), and let S be the nilpotent map on W_1 with S w_k = w_{k+1}, S w_N = 0. The conditions become

  c∧α + (Sc)∧β = 0 for all c ∈ W_1.

Write ∧V^* = ∧W_1 ⊗ ∧W_0, which is free over ∧W_1. Wedging with elements of W_1 respects this decomposition. So the conditions split over a basis of ∧W_0, and

  β_{p,p+2} = Σ_j C(k,j)·E_{p−j},  E_q := dim{(α,β) ∈ (∧^qW_1)² : c∧α + Sc∧β = 0 ∀c ∈ W_1}.

### Step 4: the pencil lemma. E_N = 2, E_{N−1} = N, E_q = 0 for q ≤ N−2 (in every characteristic)
The wedge pairing ∧^qW_1 × ∧^{N−q}W_1 → ∧^NW_1 ≅ K is perfect. Put r = N−q. Then α ↦ α* (α*(γ) = α∧γ) identifies ∧^qW_1 with the alternating r-forms on W_1. The condition is equivalent to α*(c∧γ) + β*(Sc∧γ) = 0 for all c and all γ ∈ ∧^{r−1}W_1, i.e.

  α*(c, y_2,…,y_r) = −β*(Sc, y_2,…,y_r).

* r = 0: there is no condition, so E_N = 2.
* r = 1: α* = −β*∘S with β* free, so E_{N−1} = N.
* r ≥ 2: fix y_3,…,y_r and let a(x,y) = α*(x,y,…) and b(x,y) = β*(x,y,…), so a(x,y) = −b(Sx,y). Since a is alternating, a(c,c) = 0, so b(Sc,c) = 0 for all c. Polarising and using that b is alternating gives b(Sc,y) = b(c,Sy). In the basis, b_{i+1,j} = b_{i,j+1} for 1 ≤ i,j ≤ N−1, and b_{N,j+1} = b(Sw_N,w_j) = 0. So b is constant along each anti-diagonal i+j = s (the positions in [1,N]² form a connected segment).
  - If s ≥ N+2, the segment contains (N, s−N) with s−N ≥ 2, where b = 0.
  - If s = 2i ≤ N+1, it contains (i,i), where b = 0.
  - If s = 2i+1 ≤ N+1, it contains (i+1,i), and b_{i+1,i} = b(Sw_i,w_i) = 0.
  Hence b = 0. Since y_3,… were arbitrary, β* = 0, and then α* = 0.

No division by 2 occurs, so the lemma holds in every characteristic.

### Step 5: the formula
Steps 3 and 4 give β_{p,p+2} = N·C(k,p−N+1) + 2·C(k,p−N). With N = n−1 and k = m−n−2 its generating function is G(z) = z^{n−2}(1+z)^{m−n−2}(n−1+2z). Step 2 gives, with P(z) = Σ_d β_d z^d,

  P(z) = 1 + (1+z)G(z) + [1 − (1−(m−3)z+2z²)(1+z)^{m−3}]/z.

The generating function of the conjectured numbers (whose d = 0 term vanishes because n ≥ 4) is
1 + (m−2)(1+z)^{m−3} − ((1+z)^{m−2}−1)/z − 2z(1+z)^{m−3} + z^{n−2}(1+z)^{m−n−1}[(n−1)(1+z) − (n−3)z].

Since (n−1)(1+z) − (n−3)z = n−1+2z, the n-dependent parts agree. Expanding (1+z)^{m−2} = (1+z)^{m−3} + z(1+z)^{m−3} makes the rest agree term by term. ∎

## Remarks
* The hypothesis n < m−1 is used only as k = m−n−2 ≥ 0. The boundary case n = m−2 (k = 0) is included and was checked numerically too.
* The graded Betti numbers are explicit: β_{p,p+2} = (n−1)C(m−n−2,p−n+2) + 2C(m−n−2,p−n+1), and β_{p,p+1} = β_p − β_{p,p+2}. In particular β_{p,p+2} = 0 for p ≤ n−3, which explains the n-independence of β_1,…,β_{n−3} (Conjecture 6.4 of 2512.10812).

## Computer checks (all in this folder)
* `check_betti.py`: Betti numbers from the squarefree divisor complexes Δ_s = {F : s − ΣF ∈ S} (Bruns–Herzog), so independent of Steps 1–5. All 10 pairs 6 ≤ m ≤ 9, 4 ≤ n ≤ m−2 agree with the conjecture in characteristics 2, 3 and 32003.
* `koszul_check.py`: direct sparse rank of ∂ for 𝒜. It checks the closed form of β_{p,p+2} and the conjecture for all 36 pairs with m ≤ 13, in characteristics 2, 3 and 1000003. All agree.
* `pencil.py`: E_q(N) for N ≤ 10 (and N ≤ 9 mod 2 and mod 3) equals (0,…,0,N,2), as Step 4 says.

## Lean
`solution.lean` is a complete formal proof, accepted by the checker (id `own_arXiv_2609_26752_Conjecture_6_1_113909be`; axioms propext, Classical.choice, Quot.sound only). `draft.lean` is the earlier statement-only draft.

*Statement.* S = `AddSubmonoid.closure` of {m,…,2m−1} minus {m+n, m+n+1}. Q is the polynomial ring on the minimal generators of S, defined as the nonzero elements that are not a sum of two nonzero elements (`ncard_minGens` proves there are m−2). I_S = ker(x_s ↦ t^s). β_d is the length over Q of Mathlib's `Tor_d^Q(Q/I_S, Q/(x))`, which equals its K-dimension because the variables act as zero. K is any field in any universe, and binomials with a negative lower index are 0.

*Proof.* It follows Steps 1–5, with these differences:
* The Koszul complex is built by hand on functions of finite sets. Its exactness over the polynomial ring uses the K-linear homotopy that divides a monomial by its smallest variable.
* Step 1 (reduction mod t^m) is done directly on Koszul homology.
* Step 2 is a rank count for the matrix of ∂ and its transpose.
* Steps 3 and 4 are done together in coordinates. For a p-subset F of A, let Z be the set of elements of {1,…,N} missing from F. The equations say: α(F) = 0 if c, c+1 ∉ F (including c = N); β(F) = 0 if c, c+1 ∉ F with c < N; and α(F) = β(F − (c+1) + c) if c ∉ F, c+1 ∈ F. Applying the last relation twice moves two consecutive missing elements a < b to a+1, b−1 without changing β. So β(F) = 0 when |Z| ≥ 2, and then α(F) = 0 too. The free parameters are α, β for Z = ∅ and β for |Z| = 1, which gives 2·C(k,p−N) + N·C(k,p−N+1).

## Uncertainty
The proof is checked in Lean, so what is left to compare is the formal statement with the paper. The informal proof above was also checked by hand and by computer. The standard facts it uses are: reduction modulo a regular variable, Tor = Koszul homology for standard graded algebras, and Betti numbers via the Hilbert series.
