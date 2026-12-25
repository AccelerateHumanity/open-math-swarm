# A complex symmetric unilateral weighted shift with positive weights

**Source.** C. Benhida, P. Budzyński, *On complex symmetric weighted shifts*, arXiv:2411.17664, Problems 21 and 24.

**Problem 21.** Does there exist a unilateral weighted shift W_λ in ℓ²(ℕ) with positive weights λ that is complex symmetric?
**Problem 24.** Does there exist a complex symmetric weighted shift with Λ₀ = {i : λ_i = 0} finite?

**Verdict.** Yes to both. The proof below is complete, and a formalization (`solution.lean`) was accepted by the Lean checker
(id `own_arXiv_2411_17664_Problems_21_and_24_715e4037`; axioms: propext, Classical.choice, Quot.sound).

**Conventions (those of the paper).** D(W_λ) = {f ∈ ℓ² : Σ|λ_n f(n)|² < ∞} and W_λ e_n = λ_n e_{n+1}. A conjugation is an antilinear C
with C² = I and ⟨Cf,Cg⟩ = ⟨g,f⟩. A densely defined T is complex symmetric if T ⊆ C T* C for some conjugation C.
Indices below start at 0 (the paper starts at 1).

## 1. Reduction to a matrix

**Lemma 1.** Let h : ℕ → ℝ and d : ℕ → (0,∞) be such that U_{jk} = h_{j+k} d_j d_k has orthonormal columns in ℓ².
Then W_λ with λ_n = d_n/d_{n+1} > 0 is complex symmetric.

*Proof.* Let V be the linear isometry with V e_k = u_k = (U_{jk})_j. As U is real and symmetric, (Vx)_i = ⟨x,u_i⟩ = ⟨x,Ve_i⟩, so
(VVx)_i = ⟨Vx,Ve_i⟩ = x_i and V² = I. Also V commutes with coordinatewise complex conjugation J. Hence C = VJ is a conjugation.
From the definition of U,

    λ_j U_{j+1,k} = h_{j+k+1} d_j d_k = λ_k U_{j,k+1}.        (1)

Let f, g ∈ D(W_λ). Then ⟨W_λ g, u_k⟩ = Σ_j λ_j g_j U_{j+1,k} = λ_k Σ_j g_j U_{j,k+1} = λ_k ⟨g, u_{k+1}⟩ by (1). Since
Cx = Σ_k conj(x_k) u_k in norm for every x ∈ ℓ²,

    ⟨g, C W_λ f⟩ = Σ_k λ_k f_k ⟨g, u_{k+1}⟩ = Σ_k f_k ⟨W_λ g, u_k⟩ = ⟨W_λ g, C f⟩.

So Cf ∈ D(W_λ*) and W_λ* C f = C W_λ f, i.e. W_λ f = C W_λ* C f. The domain contains all e_n, so it is dense. ∎

## 2. The matrix exists

For N ≥ 1 write U_N for the N×N block of U, a real symmetric matrix that depends only on d_j (j<N) and h_m (m ≤ 2N−2).
Put D_N = I − U_N². The pair (h,d) is *N-good* if ‖U_N‖ < 1.

**Lemma 2 (step).** Let (h,d) be N-good and k < N. There are N' > N and an N'-good pair (h',d') with d'_j = d_j for j<N,
h'_m = h_m for m<2N, and (D_{N'})_{kk} ≤ (3/4)(D_N)_{kk}.

*Proof.* Write U, D for U_N, D_N; D is positive definite. Let v = D e_k / (2√D_kk). By Cauchy–Schwarz for the form of D,

    (v·x)² ≤ Q(x)/4,  Q(x) = x·Dx = |x|² − |Ux|²,  and v_k² = D_kk/4.      (2)

Let M = 2N and N' = M+1. Put h'_{M+j} = v_j/d_j for j<N and h'_m = 0 for m ≥ M+N; put d'_M = 1, and d'_j = s for N ≤ j < M,
where s>0 is chosen below. Let U'(s) be the N'×N' block. For every s its block on [0,N) is U, and U'(s)_{Mj} = v_j for j<N.
The entries depend continuously on s ∈ ℝ. At s = 0 the rows and columns with index in [N,M) vanish, and U'(0)_{MM} = h'_{2M} = 0
because 2M ≥ M+N.

*Claim: ‖U'(0)‖ < 1.* On ℝ^{[0,N)} ⊕ ℝe_M, U'(0)(x,t) = (Ux+tv, v·x). Let q² = Q(x).
Taking x = v in (2) gives |v|² ≤ 1/4. Taking Ux for x gives (v·Ux)² ≤ Q(Ux)/4 ≤ q²/4, because
|x|² − 2|Ux|² + |U²x|² = |x − U²x|² ≥ 0 (U is symmetric), i.e. Q(Ux) ≤ Q(x). Hence

    |Ux+tv|² + (v·x)² ≤ |Ux|² + |t|q + t²/4 + q²/4 ≤ |x|² − q² + (t²+q²)/2 + (t²+q²)/4 = |x|² + t² − (t²+q²)/4.

If |Ux|² ≤ c|x|² with 0 ≤ c<1, then q² ≥ (1−c)|x|², so ‖U'(0)‖² ≤ 1 − (1−c)/4 < 1.

By continuity ‖U'(s)‖ < 1 for some s>0; fix it. Finally (D_{N'})_{kk} = 1 − Σ_{i<N'} U'(s)_{ik}² ≤ D_kk − v_k² = (3/4) D_kk,
since the entries of column k in rows i<N are unchanged. ∎

**Theorem 3.** There are h, d as in Lemma 1.

*Proof.* Start with N=1, d_0 = 1, h = 0. Apply Lemma 2 repeatedly, with k running through a sequence that takes each value
infinitely often and always has k < current N (for instance k = first component of the n-th pair in the Cantor or
square pairing). This gives N_0<N_1<… and, because old values are never changed, limit sequences h and d>0 whose N_i-blocks are the
constructed ones. For fixed k, the number δ_i(k) = 1 − Σ_{j<N_i} U_{jk}² (defined as soon as N_i>k, and then positive) is
nonincreasing in i, and is multiplied by at most 3/4 infinitely often. So δ_i(k) → 0, and the k-th column has norm 1.
For k≠l, positive definiteness of D_{N_i} gives |Σ_{j<N_i} U_{jk}U_{jl}|² = |(D_{N_i})_{kl}|² ≤ δ_i(k) δ_i(l) → 0, and the full
series converges absolutely, so its sum is 0. ∎

Lemma 1 and Theorem 3 answer Problem 21 affirmatively. For the same shift Λ₀ = ∅ is finite, which answers Problem 24 as stated.
Should one want Λ₀ nonempty: for m ≥ 1 put m zeros in front of λ. Then W = 0_{ℂ^m} ⊕ W_λ is
complex symmetric via (coordinate conjugation) ⊕ C, and |Λ₀| = m. (This remark is not part of the Lean file.)

**Consistency with the known results.** The weights are necessarily unbounded (Zhu–Li), and by Corollary 20 of the paper C cannot
map the canonical basis into D(W_λ). So W_λ is complex symmetric but not C-selfadjoint for this C (Corollary 15 of the paper).

## 3. Verification

* `solution.lean`: statement and full proof (`Swarm.Statement`, `Swarm.solution`), compiled and accepted by the checker.
  The adjoint is Mathlib's `LinearPMap.adjoint`; the statement contains both problems.
* `check_construction.py`: runs nine steps numerically (block size up to 1023) and checks at each step that the old block is kept,
  the norm stays below 1 and the treated defect drops by a factor of at most 3/4. This is an illustration, not part of the proof.

## 4. Prior art and what was not checked

Searches: the swarm's lookup (GitHub repositories, issues and tracker copies) and several web searches found no earlier solution.
The sequel *On complex symmetric weighted shifts. II* (arXiv:2503.10583) treats directed trees; a search of its text for "problem"
showed nothing that settles these questions. The one related formalization found
(facebookresearch/atlas-lean, `PalindromicWeightedShifts.lean`) concerns finite nilpotent shifts only.
Zenodo, the Palomar registry and Semantic Scholar's citation list could not be opened, so novelty is not certain.
The idea of writing C as a diagonally scaled Hankel matrix and enlarging blocks greedily came from the scouting note of this
project; the one-column step used here replaces its approximate block step.

## References

1. C. Benhida, P. Budzyński, On complex symmetric weighted shifts, arXiv:2411.17664.
2. P. Budzyński, On complex symmetric weighted shifts. II, arXiv:2503.10583.
3. S. Zhu, C. G. Li, Complex symmetric weighted shifts, Trans. Amer. Math. Soc. 365 (2013), 511–530 (cited through [1]).
