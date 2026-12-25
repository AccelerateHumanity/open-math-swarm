# Conjecture 1.3 of arXiv:2609.05058: partial results

**Source.** J. Haslegrave, P. Michaeli, A. Nixon, *Rigidity of complements of bounded-degree graphs*, arXiv:2609.05058v1, Conjecture 1.3.

**Statement.** For an n-vertex graph G, rig(G) is the largest d with 0 <= d <= n-1 such that G is generically d-rigid. M(G) is the largest d with 0 <= d <= n-1 and dn - C(d+1,2) <= |E(G)|. G is Maxwell-sharp if rig(G) = M(G). The conjecture says that every k-regular n-vertex graph with k >= (3n-6)/4 is Maxwell-sharp.

Write F for the complement of G. F is D-regular with D = n-1-k, so the hypothesis is D <= (n+2)/4. Put d = n-1-r. Then dn - C(d+1,2) = C(n,2) - C(r+1,2). So M(G) = n-1-r0, where r0 is the least r >= 0 with C(r+1,2) >= |E(F)|.

Known cases (from the paper): D = 0 is trivial. D = 1 is Lew's conjecture, proved in the paper. D = 2 is proved in the paper when F has no C3 or C4 component (Theorem 1.4).

**Verdict: partial.** The conjecture holds in the following cases:
1. D <= (n+3)/16, that is, n >= 16D - 3. This is the whole conjecture for k >= (15n-19)/16.
2. D = 2 for every n. So the (n-3)-regular case is complete, including complements with C3 or C4 components. For n >= 16 this follows from Theorem A; for n in {6, 8, 9, 10, 15} it is a computer certificate.
3. D = 1 for every n. This gives a new, independent proof of Lew's conjecture.
4. D = 3 for every n except possibly n = 24 and n = 30. For n <= 18 this is a computer certificate over all cubic graphs.
5. For each D, every n outside an explicit finite list (`cond.py`): exactly the n where the counting condition Cond below fails.

Theorem A also applies to F that are not regular. If Δ(F) <= r0/4, the complement of F is Maxwell-sharp. This gives cases of Conjecture 1.2 of the same paper.

## Theorem A

Let F be a graph on n vertices with Δ(F) <= D and E = |E(F)|. Let 1 <= r <= n-1 satisfy

  Cond(r,D,E): (r-k)(p-k) + k(k+1)/2 >= min(pD, E) for all 1 <= p <= n and 0 <= k <= min(r, floor(p/2)).

Then the complement G of F is generically (n-1-r)-rigid.

**Corollary B.** If E <= C(r+1,2) and 4D <= r <= n-1, then Cond holds. In particular, if Δ(F) <= r0/4, then G is Maxwell-sharp (take r = r0; note r0 <= n-1 because E <= C(n,2)).

*Proof of B.* Put f(k) = (r-k)(p-k) + k(k+1)/2. Then f(k) - f(k+1) = p + r - 3k - 2.
- If p >= 2r, the range is k <= r. For k <= r-1 the difference is at least p - 2r + 1 > 0, so the minimum is f(r) = C(r+1,2) >= E.
- If p < 2r, the range is k <= floor(p/2). For k+1 <= floor(p/2) the difference is at least r - p/2 + 1 > 0, so the minimum is at k = floor(p/2), and pD <= pr/4.
  - p even: f(p/2) - pr/4 = (p/8)(2r - p + 2) > 0.
  - p odd, with p <= 2r - 1: f((p-1)/2) - pr/4 = r(p+2)/4 - (p²-1)/8 >= (p+1)(p+2)/8 - (p²-1)/8 > 0. ∎

**Corollary C (regular case).** Let F be D-regular, D >= 1. Then r0 >= 4D if and only if (4D-1)·4D/2 < nD/2, that is, n >= 16D - 3. So the conjecture holds whenever n >= 16D - 3. More generally it holds whenever Cond(r0, D, nD/2) holds. `cond.py` lists, for each D <= 8, the n in the conjecture's range (n >= 4D-2) where Cond fails:
- D=1: none
- D=2: 6, 8, 9, 10, 15
- D=3: 10, 12, 14, 16, 18, 24, 30
- D=4: 14-27, 31-33, 38, 39
- larger D: see the output of `cond.py`

## Proof of Theorem A

Notation: V is the vertex set, |V| = n, and d = n-1-r.

Let S_F be the space of symmetric n x n matrices C with C_uv = 0 unless uv is an edge of F. In particular the diagonal is zero, and dim S_F = E. For an r x n matrix Y, let Φ_Y : S_F -> Sym_r be the map C ↦ Y C Y^T. Call Y *F-independent* if Φ_Y is injective. Equivalently, the E matrices y_u y_v^T + y_v y_u^T, one for each edge uv of F, are linearly independent, where y_u is column u of Y.

**Step 1 (independence gives infinitesimal rigidity).** Let q : V -> R^d and Y real with Y[1 q] = 0 (that is, Y1 = 0 and Σ_u y_u q_u^T = 0). Suppose Y is F-independent. Let w satisfy <q_u - q_v, w_u - w_v> = 0 for every edge uv of G. Put C_uv = <q_u - q_v, w_u - w_v>. Then C is symmetric, zero on the diagonal and on the edges of G, so C ∈ S_F. Expand

  C_uv = <q_u,w_u> + <q_v,w_v> - <q_u,w_v> - <q_v,w_u>.

The entry (i,j) of Y C Y^T is Σ_{u,v} y_iu C_uv y_jv.
- The first term gives (Σ_u y_iu <q_u,w_u>)(Σ_v y_jv) = 0.
- The second term vanishes in the same way.
- The third term gives <Σ_u y_iu q_u, Σ_v y_jv w_v> = 0.
- The fourth term vanishes in the same way.

So Φ_Y(C) = 0, hence C = 0. So ker R(G,q) = ker R(K_n,q).

**Step 2 (finite field).** Let K = F_q with q a large prime and Y uniform in K^{r x n}.

(A) *Bad Y: Φ_Y is not injective.* Take C ≠ 0 in S_F with Y C Y^T = 0, and let p = rank C.

- *Counting C.* A symmetric matrix of rank p has a nonsingular principal p x p submatrix C[I,I], and then C = C[:,I] C[I,I]^{-1} C[I,:] with C[:,I] = C[I,:]^T. So C is determined by I and the entries of C[I,:]. These entries lie on the edges of F that meet I, and there are at most e := min(pD, E) of them. Since the condition is invariant under scaling, count C up to scalars: at most 2q^{e-1} classes for each I.

- *Counting Y for fixed C.* Let B(x,y) = x C y^T. Its radical is ker C, of dimension n-p, so B induces a nondegenerate form on Q := K^n / ker C, which has dimension p. Let k = rank(YC), and let J be the first set of k rows whose images y_jC form a basis of the row space of YC. The images ū_j (j ∈ J) are independent in Q, pairwise B-orthogonal and B-isotropic.
  - Count these sequences one vector at a time. ū_i must lie in W_i = <ū_1..ū_{i-1}>^⊥, which has dimension p-i+1 and radical exactly <ū_1..ū_{i-1}>. If p-i+1 > i-1, the quadratic form x ↦ B(x,x) on W_i is nonzero (char K ≠ 2), so by Schwartz–Zippel it has at most 2q^{p-i} zeros. Otherwise no admissible ū_i exists. In particular k <= p/2.
  - Each ū_j has q^{n-p} lifts to a row y_j.
  - Every other row y has yC in span{y_jC}, so it lies in a set of size q^{k+n-p}.
  - So, for fixed J, the number of Y is at most 2^k q^{rn - f(k)}, where f(k) = (r-k)(p-k) + k(k+1)/2.

- *Total.* Under Cond, f(k) >= e. Summing over p, I, the classes of C, J and k, the number of bad Y is at most c(n,r) q^{rn-1}.

(B) *Bad Y: some e_u lies in the row space of Y.* Write e_u = sY with s_i ≠ 0. Then row i of Y is determined by s and the other rows. This gives at most n r q^{r+(r-1)n} <= n r q^{rn-1} matrices Y, since r <= n-1.

So for large q there is a Y that is F-independent and has no e_u in its row space. Since the row space of Y is the annihilator of ker Y, every u has a kernel vector with nonzero u-coordinate. Since q > n, some λ ∈ ker Y has all coordinates nonzero. Replace Y by Y diag(λ). This preserves F-independence, because C ↦ ΛCΛ is a bijection of S_F. Now Y1 = 0 and dim ker Y >= n-r = d+1. Extend 1 by d vectors of ker Y to an independent family. These give p0 : V -> K^d with Y[1 p0] = 0, and [1 p0] has full column rank. Let L be a left inverse of [1 p0].

**Step 3 (lift to generic points).** Lift Y and L to integer matrices. For indeterminate p, with P = [1 p], put

  Y(p) = det(LP) Y - Y P adj(LP) L.

Then Y(p) P = det(LP) YP - YP·det(LP) = 0 identically.

Fix an E x E minor of Φ_Y that is nonzero mod q. The same minor of Φ_{Y(p)} is a polynomial in Z[p]. Mod q at p0 we have LP0 ≡ I and YP0 ≡ 0, so Y(p0) ≡ Y and the minor is nonzero. So the polynomial is not zero, and it does not vanish at any generic real p.

At such p, Step 1 applies to Y(p), so rank R(G,p) = rank R(K_n,p) = dn - C(d+1,2). Here n >= d+1 and p is generic. By the Asimow–Roth theorem, G is generically d-rigid. ∎

The proof follows the companion proof of Conjecture 1.7 (work/p01/2609_05058_Conjecture_1_7_catalogue_2609_05058_04, checked in Lean there). The difference is that it uses one symmetric matrix Y in place of the pair (Y,Z). That is what makes the count match Maxwell's count, C(r+1,2) equations against E unknowns, instead of losing a factor of 2.

## Computations (rigorous certificates)

`rigcheck.py` reads graphs F (graph6) and works with d = M(G). It picks random integer points p and computes the rank of R(G,p) modulo the prime 2147483629. Full rank dn - C(d+1,2) modulo the prime implies full rank over Q at that integer point, so generic rank is full and G is generically d-rigid. So a "certified" answer is a proof. A failure to certify would only be evidence.

Sanity check: the complement of K3,3 (n=6, D=3, outside the conjecture's range) is correctly not certified.

Results:
- D=2, all 2-regular graphs (from `nauty-geng -d2 -D2`): n=6 (2 graphs), 8 (3), 9 (4), 10 (5), 15 (17). All certified.
- D=3, all cubic graphs: n=10 (21), 12 (94), 14 (540), 16 (4207), 18 (42110). All certified (see run_d3.sh; result recorded below).

Other checks:
- `count_check.py` brute-forces the Y-count bound of Step 2(A) over F_3 and F_5 for small n and r (at most 40 random C for each case). No violation was found.
- `test_thm.py` checks the conclusion of Theorem A on 38 random graphs (regular and not) where Cond holds. All were Maxwell-sharp.

## What remains open

- D=3 with n = 24 and n = 30.
- D=4 with n ∈ {14..27, 31..33, 38, 39}, and similar finite lists for each D >= 4.
- In general the range (n+3)/16 < D <= (n+2)/4 is open for large n: Cond fails there, because the k = p/2 term needs D <= about r/4.

## Lean

The result is partial, so the Statement of the conjecture cannot be proved. No Lean file was submitted. The Lean development for Conjecture 1.7 (same folder family) contains most of the needed infrastructure: rigidity, genericity, the finite-field counting and the lifting. Adapting it to the symmetric version of Theorem A is a natural next step.

## Prior art

- cloud/prior.py (GitHub and trackers) and web searches found nothing that settles Conjecture 1.3, or that contains Theorem A.
- Zenodo, the Palomar registry and Semantic Scholar (citations) could not be reached from this machine.

## References

- J. Haslegrave, P. Michaeli, A. Nixon, arXiv:2609.05058 (introduction and definitions read).
- M. Krivelevich, A. Lew, P. Michaeli, *Minimum degree conditions for graph rigidity*, arXiv:2412.14364 (as quoted).
- L. Asimow, B. Roth, *The rigidity of graphs*, Trans. AMS 245 (1978).
