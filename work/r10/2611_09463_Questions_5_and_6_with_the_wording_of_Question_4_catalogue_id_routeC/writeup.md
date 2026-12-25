# Which real Banach spaces have Šemrl's Properties B and C

**Source.** R. Wang, L. Tang, J. Luo, *Step-isometries on Banach spaces*, arXiv:2611.09463, Questions 5 and 6 (wording of Question 4);
originally Problems 5.2, 5.3 of P. Šemrl, *Step-isometries*, J. Funct. Anal. 280 (2021) 108961 (not opened; quoted through the arXiv paper).

**Question.** X real Banach, A ⊂ X dense, f : A → X a *step-isometry*: ⌊‖x−y‖⌋ = ⌊‖f(x)−f(y)‖⌋ for x,y ∈ A.
*Property B*: every almost surjective step-isometry (every point of X within a fixed δ of f(A)), for every dense A, extends to a surjective affine isometry of X.
*Property C*: the same for step-isometries with dense image. Questions 5, 6: characterize the X with Property B, resp. C.
(Question 4, Property A, is not treated here.)

**Verdict.** A characterization valid for every real Banach space, separable or not (Theorem 1), with complete proof modulo the standard theorems listed below.
B and C are equivalent, and equivalent to rigidity of step-isometric bijections X → X. The simpler guess "X fails B iff X contains a nonzero
M-ideal isometric to some C_0(L)" is **false**: "if" holds (Cor. 3), "only if" fails for a separable subspace of C[0,1] (Section 6).
"Characterize" is open-ended; whether this criterion is the kind of answer wanted is a matter of judgement.

## 1. Statement

K = K_X := weak*-closure of ext B_{X*}, a symmetric weak*-compact set, ‖x‖ = max_{φ∈K} |φ(x)|. All topology on K is weak*.
A function f : K → R is *homogeneous* if f(rφ) = r f(φ) whenever r ∈ R and φ, rφ ∈ K. Every x ∈ X is a continuous homogeneous function on K, φ ↦ φ(x).

**Theorem 1.** For a real Banach space X the following are equivalent.

1. X fails Property B.
2. X fails Property C.
3. There is a bijective step-isometry X → X that is not an isometry.
4. There are a nonempty relatively open N ⊂ K∖{0} and m : N → {1,2,3,…} such that
   - (a) if φ ∈ N, r ≠ 0, rφ ∈ K, then rφ ∈ N and m(φ) = |r| m(rφ);
   - (b) every φ ∈ N has a neighbourhood in N on which m(ψ) divides m(φ);
   - (c) every continuous homogeneous f : K → R vanishing on K∖N is given by an element of X.

**Complement.** In (4), J_N := {x ∈ X : φ(x) = 0 for φ ∈ K∖N} is a nonzero M-ideal of X, and it is a G-space in Grothendieck's sense
(it is the set of *all* f ∈ C(K) satisfying the relations f(rφ) = r f(φ) and f = 0 on K∖N).
So a real Banach space with no nonzero M-ideal that is a G-space has Properties B and C.

**Standard facts used.** [S] (Theorem 2.2 of the paper; Omladič–Šemrl, Šemrl–Väisälä) an almost surjective ε-nearisometry fixing 0 is within 2ε of a surjective linear isometry.
[Mz] In a separable Banach space the Gâteaux smooth points are dense in the sphere. [Ch] Choquet's lemma: weak*-open slices of B_{X*} containing an extreme point φ form a neighbourhood base at φ.
[Mi] Krein–Milman and Milman's converse. [3B] 3-ball characterization of M-ideals (Alfsen–Effros; Harmand–Werner–Werner, Thm I.2.2). Stone–Weierstrass, Tietze, Hahn–Banach, Riesz.

## 2. (4) ⇒ (3), and (3) ⇒ (2) ⇒ (1)

(3)⇒(2): a bijection X→X has dense image; if it extended to (i.e. were) an affine isometry it would be an isometry. (2)⇒(1): dense image implies almost surjective.

(4)⇒(3). For k ≥ 1 put D_k = {φ ∈ K : φ ∉ N or m(φ) ∤ k}; it is closed by (b), and contains 0 if 0 ∈ K. Let E_R = ∪_{k≤R} kK (compact) and Z_R = ∪_{k≤R} kD_k (closed), subsets of X*.

*(2.1)* If 0 ≠ ξ = kφ = k'φ' with φ,φ' ∈ K, k,k' ≥ 1, then φ ∈ D_k iff φ' ∈ D_{k'}. Indeed φ' = (k/k')φ; by (a) φ ∈ N iff φ' ∈ N, and then m(φ') = (k'/k) m(φ), so k'/m(φ') = k/m(φ).

Fix φ_0 ∈ N, k_0 = m(φ_0), ξ_0 = k_0φ_0. By (2.1) ξ_0 ∉ Z_{k_0}. Urysohn gives a continuous C : E_{k_0} → [0,1], zero on Z_{k_0}, C(ξ_0) = 1.
Inductively extend C from E_R to E_{R+1} = E_R ∪ (R+1)K with C = 0 on (R+1)D_{R+1}: by (2.1) the prescriptions agree on E_R ∩ (R+1)D_{R+1}, and Tietze applies.
So C is defined on E = ∪_k kK, 0 ≤ C ≤ 1, each φ ↦ C(kφ) is continuous on K, and C(kφ) = 0 for φ ∈ D_k.
Replace C(ξ) by (C(ξ)+C(−ξ))/2 (all sets are symmetric), then multiply by β(ξ(x_0)), where ξ_0(x_0) = 1 and β : R → [0,1] is continuous, even, β(1)=1, supported in {a ≤ |t| ≤ b}, 0<a<1<b.
All properties persist, C is even and C(ξ_0) > 0.

Put n(φ) = Σ_{k≥1} C(kφ) and
  p_φ(t) = (1/(1+n(φ))) Σ_{k≥1} C(kφ) sin(2πkt)/(2πk), φ ∈ K, t ∈ R.
Only k with a ≤ k|φ(x_0)| ≤ b contribute, so the sums are finite, and p_φ = 0 if φ(x_0) = 0. Properties:

- *Lipschitz, periodic.* p_φ(t+1) = p_φ(t), and |p_φ'| ≤ n/(1+n) < 1.
- *Continuity in φ for fixed t* (hence joint continuity, by the Lipschitz bound). Near φ with φ(x_0) ≠ 0 only finitely many fixed k matter. If φ(x_0) = 0, then for ψ near φ every contributing k is ≥ a/|ψ(x_0)|, so |p_ψ(t)| ≤ |ψ(x_0)|/(2πa) → 0.
- *Homogeneity:* p_{rφ}(t) = r p_φ(t/r) for φ, rφ ∈ K, r ≠ 0. For r = −1: C is even and sin odd, so p_{−φ}(t) = p_φ(t) = −p_φ(−t). For r > 0: if φ ∉ N both sides vanish. If φ ∈ N, a nonzero term k of p_{rφ} has m(rφ) | k; since m(rφ) = m(φ)/r, l := kr is a positive integer multiple of m(φ), and krφ = lφ. Conversely every l with C(lφ) ≠ 0 is a multiple of m(φ), and k = l/r is a multiple of m(rφ). So k ↔ l = kr is a bijection of nonzero terms, n(rφ) = n(φ), and sin(2πkt)/k = r sin(2πl t/r)/l.
- p_φ = 0 for φ ∉ N.

Let g_φ(t) = t + p_φ(t): an increasing homeomorphism of R with g_φ(t+1) = g_φ(t)+1, so for integers k ≥ 1
  (2.2) |s−t| < k ⇔ |g_φ(s)−g_φ(t)| < k.
For x ∈ X the function φ ↦ p_φ(φ(x)) is continuous on K, homogeneous (p_{rφ}(rφ(x)) = r p_φ(φ(x)); at 0 it is 0) and zero off N. By (c) it is an element of X. Hence there is F(x) ∈ X with
  φ(F(x)) = g_φ(φ(x)) for all φ ∈ K.
Similarly q_φ(t) = g_φ^{-1}(t) − t is jointly continuous, homogeneous in the same sense and zero off N, so G(y) := y + [φ ↦ q_φ(φ(y))] ∈ X, and F, G are mutually inverse.
As ‖x−y‖ = max_K |φ(x−y)| is attained, (2.2) gives ‖x−y‖ < k ⇔ ‖F(x)−F(y)‖ < k. So F is a bijective step-isometry, F(0) = 0.
If F were an isometry it would be linear (Mazur–Ulam), so g_{φ_0} would be linear on φ_0(X) = R and p_{φ_0}, being bounded, would be 0; but its k_0-th sine coefficient is C(ξ_0)/(2πk_0(1+n)) > 0. ∎

## 3. (1) ⇒ (4): one-dimensional reduction

Let X fail B. By [S] (Lemma 2.3 of the paper) and a translation there are a dense A ∋ 0 and a step-isometry F : A → X with F(0) = 0, ‖F(x)−x‖ ≤ M on A, F ≠ id. (If F = id, the original map is the restriction of a surjective affine isometry.)

**Lemma 3.1.** For φ ∈ K, x,y ∈ A and d ∈ {0,1}: φ(y)−φ(x) > d ⇒ φ(Fy)−φ(Fx) ≥ d; and φ(y)−φ(x) < 1 ⇒ φ(Fy)−φ(Fx) ≤ 1.

*Proof.* *Step 1: X separable (or just: F : D → Y with D dense in a separable Y), φ = j(u) the support functional at a smooth unit vector u.* Choose c with c+φ(y) > d, c+φ(x) < 0, and z_k ∈ A with ‖z_k + (k+c)u‖ < 1/k.
By smoothness ‖z_k − w‖ = k + c + φ(w) + o(1) for each fixed w. So for large k, ‖z_k−y‖ ≥ k+d, ‖z_k−x‖ < k, hence ‖Fz_k−Fy‖ − ‖Fz_k−Fx‖ ≥ d. Since F(z_k)/k → −u, and −φ is the support functional at −u, Lemma 2.5 of the paper gives ‖Fz_k−Fy‖−‖Fz_k−Fx‖ → φ(Fy)−φ(Fx). For the last claim take c with c+φ(y) < 1, c+φ(x) > 0: then ‖z_k−y‖ < k+1, ‖z_k−x‖ ≥ k, so the difference of image distances is < 1; pass to the limit.
*Step 2: separable case, φ ∈ ext B.* The implications have weak*-open hypotheses and weak*-closed conclusions, so the set of φ satisfying them for given x,y is weak*-closed. The functionals j(u) form a symmetric norming set by [Mz], so by Hahn–Banach and [Mi] their weak*-closure contains ext B.
*Step 3: general X, φ ∈ ext B_{X*}.* Fix x,y ∈ A. Build separable subspaces Y_0 ⊂ Y_1 ⊂ … and countable D_n ⊂ A with x,y,0 ∈ D_0 such that D_n has Y_n in its closure, Y_{n+1} ⊃ D_n ∪ F(D_n), and, for a countable dense Q_n ⊂ Y_n, every finite S ⊂ Q_n and rational ε > 0, Y_{n+1} contains some x' for which there is α with φ(x') > α and {ψ ∈ B_{X*} : ψ(x') > α} ⊂ {ψ : |ψ(q)−φ(q)| < ε, q ∈ S}; this exists by [Ch]. Let Y be the closure of ∪Y_n and D = ∪D_n; D is dense in Y and F(D) ⊂ Y.
Every ψ ∈ B_{Y*} extends to B_{X*}, so the slices {ψ ∈ B_{Y*} : ψ(x') > α} form a neighbourhood base at φ|_Y in B_{Y*}. If φ|_Y = (ψ_1+ψ_2)/2 with ψ_i ∈ B_{Y*}, each such slice contains ψ_1 or ψ_2, so one of them lies in every member of a base (directedness), i.e. equals φ|_Y. Hence φ|_Y ∈ ext B_{Y*} (it is in B_{Y*}), and Step 2 applies to F|_D : D → Y.
*Step 4.* Closedness (Step 2) passes from ext B_{X*} to K. ∎

For φ ∈ K∖{0}, φ(A) is dense in R. Put g_φ(t) = sup{φ(Fx) : x ∈ A, φ(x) < t}. By Lemma 3.1 (d=0) g_φ is finite, nondecreasing, left-continuous, and
  (3.1) g_φ(φ(x)) ≤ φ(Fx) ≤ g_φ(φ(x)+), |g_φ(t) − t| ≤ M.
The other two implications give g_φ(t+1) = g_φ(t)+1 at all but countably many t, so everywhere by left-continuity. Thus p_φ(t) := g_φ(t) − t is **1-periodic**, bounded by M, of variation ≤ 2 on a period.

*(3.2) Continuity.* If φ_i → φ ≠ 0 in K (nets) and t is a continuity point of g_φ then g_{φ_i}(t) → g_φ(t): choose x,y ∈ A with φ(x) < t < φ(y), close to t; eventually φ_i(x) < t < φ_i(y), so φ_i(Fx) ≤ g_{φ_i}(t) ≤ φ_i(Fy), and the limits φ(Fx), φ(Fy) are close to g_φ(t). As the functions are monotone and uniformly bounded on [0,1], convergence on a finite set of continuity points sandwiches them, so g_{φ_i} → g_φ in L¹[0,1].
Also (φ,t) ↦ g_φ(t) is lower semicontinuous on (K∖{0})×R (it is a sup over x of functions with {>α} = {φ(Fx) > α, φ(x) < t}), and likewise g_φ(t+) is upper semicontinuous; so p is Borel and the set of (φ,t) with g_φ discontinuous at t is Borel.

Let c_k(φ) = ∫_0^1 p_φ(t) e^{−2πikt} dt, k ∈ Z. Then c_k is continuous on K∖{0}, c_{−k} = conj c_k, and |c_k| ≤ 1/|k| for k ≠ 0.

*(3.3) Homogeneity.* Let φ, rφ ∈ K∖{0}. From the definition g_{rφ}(t) = r g_φ(t/r) off a countable set (for r<0 the sup becomes an inf, giving r g_φ((t/r)+)). So p_{rφ}(t) = r p_φ(t/r) a.e., and comparing Bohr–Fourier coefficients (means over R against e^{−2πikt})
  c_k(rφ) = r c_{kr}(φ), where c_ω(φ) := 0 for ω ∉ Z.

Define N = {φ ∈ K∖{0} : c_k(φ) ≠ 0 for some k ≥ 1}, S(φ) = {k ≥ 1 : c_k(φ) ≠ 0}, m(φ) = gcd S(φ) on N.
N is open. By (3.3) (and c_{−k} = conj c_k) S(rφ) = S(φ)/|r|, which gives (a). A finite subset of S(φ) has gcd m(φ) and its elements stay in S(ψ) for ψ near φ; this gives (b).
If φ ∈ K∖N, φ ≠ 0, then p_φ is a.e. constant, so by left-continuity and (3.1) φ(Fx) = φ(x) + const on A, and x = 0 gives const = 0. Thus
  (3.4) φ(Fx − x) = 0 for x ∈ A, φ ∈ K∖N.
Since F ≠ id and K is norming, N ≠ ∅.

## 4. (1) ⇒ (4)(c): a Fourier argument on X*

X embeds isometrically in C(K) as a closed subspace. By Hahn–Banach and Riesz it suffices to prove: *if μ is a finite signed Radon measure on K with ∫φ(x) dμ(φ) = 0 for all x ∈ X, then ∫ f dμ = 0 for every bounded Borel homogeneous f on K vanishing off N.*
Set p_0 = 0.

**Step 1.** *Averaged identity.* As |μ| is Radon and K∖{0} is the union of the open sets {φ(w) ≠ 0}, w ∈ X, there are w_1,w_2,… ∈ X with |μ|-almost every φ ≠ 0 satisfying φ(w_j) ≠ 0 for some j; scale so that ‖w_j‖ ≤ 2^{−j}. Let s_j be independent uniform on [0,1] and z' = Σ s_j w_j. If some φ(w_j) ≠ 0 then φ(z') has an atomless law. So for v_1,…,v_q ∈ X, ε > 0 and σ ∈ R^q, the vector z = εz' + Σσ_i v_i has, by Fubini, almost surely the property that for |μ|-a.e. φ ≠ 0, φ(z) is a continuity point of g_φ. (Parameter spaces are second countable, so Borel sets of products cause no trouble.)
For such z take x_i ∈ A, x_i → z. Then φ(Fx_i − x_i) → p_φ(φ(z)) for |μ|-a.e. φ, boundedly by M, while ∫φ(Fx_i − x_i)dμ = 0 because Fx_i − x_i ∈ X. Hence
  (4.1) ∫_K p_φ(φ(z)) dμ(φ) = 0.

**Step 2.** Let h be a Schwartz function on R^q with ĥ(0) = 0, ĥ(τ) = ∫h(σ)e^{2πiσ·τ}dσ. Write φ(v) = (φ(v_1),…,φ(v_q)). Multiply (4.1) by h(σ) and integrate over σ, for almost every fixed value of (s_j), then let ε → 0 through 1/i. For φ(v) ≠ 0, ∫h(σ)p_φ(εφ(z')+σ·φ(v))dσ → ∫h(σ)p_φ(σ·φ(v))dσ (continuity of translation in L¹_loc), boundedly; for φ(v) = 0 the inner integral is p_φ(εφ(z'))ĥ(0) = 0. So
  ∫_{φ(v)≠0} ∫h(σ)p_φ(σ·φ(v)) dσ dμ(φ) = 0.
p_φ has bounded variation, so its Fourier series converges boundedly to p_φ a.e.; the k = 0 term contributes c_0(φ)ĥ(0) = 0. With η = ĥ:
  (4.2) ∫_K Σ_{k≠0} c_k(φ) η(kφ(v_1),…,kφ(v_q)) dμ(φ) = 0
for every η ∈ C_c^∞(R^q) with η(0) = 0. (Below, η is supported in {a<|t_1|<b}, so terms with φ(v) = 0 vanish.)

**Step 3.** Fix w ∈ X∖{0}, 0<a<b, W = {ξ ∈ X* : a < |ξ(w)| < b}. For φ ∈ K,
  Σ_{k≠0, kφ∈W} |c_k(φ)| ≤ 2 Σ_{a/|φ(w)|<k<b/|φ(w)|} 1/k ≤ 2(1 + log(b/a)).
(The least k in the sum is ≥ 1, the first term is at most 1, the rest at most log of the ratio of endpoints.)
So λ(H) = ∫_K Σ_{k≠0, kφ∈W} c_k(φ)H(kφ) dμ(φ) defines a finite complex Radon measure on the σ-compact space E^±∩W, E^± = ∪_{k≠0} kK: it is an absolutely convergent sum of images of measures c_kμ under φ ↦ kφ.
By (4.2) λ kills the algebra 𝒜 of functions η(ξ(v_1),…,ξ(v_q)) with v_1 = w, η ∈ C_c^∞ supported in {a<|t_1|<b}. 𝒜 separates points of W, vanishes nowhere on W, and is stable under composition with smooth κ, κ(0) = 0 (truncation). By Stone–Weierstrass on compacta, λ(H) = 0 for bounded continuous H on E^±∩W, hence λ = 0 and λ(H) = 0 for all bounded Borel H.

**Step 4.** For ξ = kφ ∈ E^±∖{0} put C(ξ) = k c_k(φ), and f(ξ) = k f(φ) for the given homogeneous f. Both are well defined: if ξ = kφ = k'φ' then φ' = (k/k')φ and c_{k'}(φ') = (k/k')c_k(φ) by (3.3). They are Borel on each kK, hence on E^±. Put
  n_W(φ) = Σ_{k≠0, kφ∈W} |C(kφ)|² (finite sum).
If φ, rφ ∈ K, then the points ξ = kφ ∈ W, k ∈ Z∖{0}, with C(ξ) ≠ 0 are the same as those obtained from rφ (by (3.3), c_{k'}(rφ) ≠ 0 forces k'r ∈ Z, and symmetrically). So n_W(rφ) = n_W(φ), and n_W(ξ) := n_W(φ) is well defined where C(ξ) ≠ 0. Let
  H(ξ) = conj(C(ξ)) f(ξ)/n_W(ξ) if ξ ∈ W, C(ξ) ≠ 0, and H = 0 otherwise.
Then c_k(φ)H(kφ) = |C(kφ)|² f(φ)/n_W(φ), so Σ_k c_k(φ)H(kφ) = f(φ)·1[n_W(φ)>0], and the sum of absolute values is ≤ |f(φ)|. H may be unbounded, but applying Step 3 to H·1[|H| ≤ j] and letting j → ∞ (dominated convergence) gives
  ∫ f·1[n_W>0] dμ = 0.
Let a ↓ 0, b ↑ ∞: n_W(φ) > 0 eventually iff φ ∈ N and φ(w) ≠ 0. So ∫ f·1[φ(w) ≠ 0] dμ = 0 for every w and every bounded Borel homogeneous f vanishing off N.
Apply this with w = w_j to f·1[φ(w_i) = 0 for i<j], again Borel and homogeneous, and add over j: ∫ f dμ = 0. This proves (c) and Theorem 1. ∎

## 5. M-ideals

**Proof of the Complement.** By (c), J_N is exactly the set of continuous homogeneous functions on K vanishing off N. It is nonzero: apply Section 2 to N, m; F(x)−x ∈ J_N and F ≠ id. It is a G-space by definition.
M-ideal: let y_1,y_2,y_3 ∈ B_{J_N}, x ∈ B_X. Put e(φ) = max_i |y_i(φ)| and y(φ) = max(−e(φ), min(e(φ), φ(x))). Then e(rφ) = |r|e(φ), so y is continuous, homogeneous, and zero off N, i.e. y ∈ J_N.
Where |φ(x)| ≤ e: |φ(x)+y_i−y| = |y_i| ≤ 1. Otherwise φ(x)−y = ±(|φ(x)|−e) and |φ(x)+y_i−y| ≤ |φ(x)| ≤ 1. So ‖x+y_i−y‖ ≤ 1, and [3B] applies. ∎

**Corollary 3.** If X has a nonzero M-ideal J isometric to C_0(L), L locally compact Hausdorff, then X fails B and C.
*Proof.* X* = J* ⊕_1 J^⊥, where φ ∈ J* is identified with its unique norm-preserving extension, and ext B_{X*} = ext B_{J*} ∪ ext B_{J^⊥}. Let N = K∖J^⊥, open in K. If φ ∈ N is the limit of φ_i ∈ ext B_{X*}, then eventually φ_i|_J ≠ 0, so φ_i|_J = ±δ_{l_i}, and φ|_J ≠ 0 is a weak*-limit of these, so φ|_J = ±δ_l. As ‖φ‖ ≤ 1, φ is the unique extension. So N = {±δ̂_l : l ∈ L} (all of these are extreme, hence in K), all of norm 1. Take m ≡ 1: (a), (b) are clear.
(c): restriction to J is a continuous bijection of N onto {±δ_l}; it is a homeomorphism, because if δ̂_{l_i}|_J → δ_l then any cluster point of δ̂_{l_i} in B_{X*} is a norm-one extension of δ_l. If f is as in (c), l ↦ f(δ̂_l) is continuous, and {|f| ≥ ε} is compact in N, so this function is in C_0(L) = J; the corresponding x ∈ J agrees with f on N, and is 0 on K∩J^⊥. ∎
This contains the known failures c_0, c, ℓ_∞, C(K), and all X with an ℓ_∞-summand R (the reflexive case, Theorem 5.12 of the paper).

## 6. The C_0(L)-criterion is not necessary; the arithmetic condition matters

Let a_n = 1−2^{−n} (n ≥ 2), and let b_n (n ≥ 2) be distinct points, dense in [0,1], different from 1 and all a_i. For reals ρ_n with 0<|ρ_n| ≤ 1/2, ρ_n → 0, let
  X_ρ = {f ∈ C[0,1] : f(a_n) = ρ_n f(b_n) for all n ≥ 2}. (Then f(1) = 0.)

**Lemma 6.1.** For X = X_ρ: K = {±δ_t : t ∈ [0,1]}; δ_1 = 0; δ_{a_n} = ρ_nδ_{b_n}; for t ∈ T := [0,1)∖{a_n}, δ_t is extreme of norm 1; δ_s, δ_t are linearly independent for s ≠ t in T.
*Proof.* Given distinct s,t ∈ T and h ∈ C[0,1] vanishing near 1 choose tents τ_n, 0≤τ_n≤1, τ_n(a_n)=1, with disjoint supports avoiding s,t,1. The map f ↦ (1−Στ_n)h + Σρ_n f(b_n)τ_n is a contraction (constant 1/2) of C[0,1] into itself (the series converges uniformly as ρ_n → 0 and the supports are disjoint). Its fixed point f lies in X, f = h at s,t, and ‖f‖ ≤ max(‖h‖, ‖f‖/2), so ‖f‖ ≤ ‖h‖. This gives independence and norm 1. With h(s) = 1, 0 ≤ h < 1 elsewhere, |f(t')| = 1 forces t' = s, f(s) = 1. The set {±δ_t} is weak*-compact and norming, so contains ext B_{X*} by Milman; the weak*-compact face {φ ∈ B_{X*} : φ(f) = 1} has extreme points among the ±δ_t with ±f(t) = 1, i.e. only δ_s; so δ_s is extreme. T is dense in [0,1], which gives K. ∎

**(i)** ρ_n = 1/n: *X fails B and C but has no nonzero M-ideal isometric to any C_0(L).*
Take N = K∖{0}, m(±δ_t) = 1 for t ∈ T, m(±δ_{a_n}) = n. (a) holds since by the Lemma the only proportional pairs, up to sign, are δ_{a_n} = δ_{b_n}/n. (b) holds since each a_n has a neighbourhood containing no other a_i, and each t ∈ T a neighbourhood containing none. (c) A continuous homogeneous f on K gives t ↦ f(δ_t), which is continuous and satisfies the defining relations, so is in X. So Theorem 1 applies.
Suppose J ≠ 0 is an M-ideal isometric to C_0(L). Some f ∈ J is nonzero on an open set, hence at some b_n; so δ_{b_n}|_J ≠ 0, and as δ_{b_n} is extreme and not in J^⊥, δ_{b_n}|_J ∈ ext B_{J*} has norm 1. Let s_i ∈ T, s_i → a_n. Then δ_{s_i}|_J → δ_{a_n}|_J = (1/n)δ_{b_n}|_J ≠ 0, so eventually δ_{s_i} ∉ J^⊥ and δ_{s_i}|_J ∈ ext B_{J*} = {±δ_l}. In C_0(L)* the weak*-closure of {±δ_l} consists of elements of norm 1 or 0, but the limit has norm 1/n ∈ (0,1/2]. Contradiction. ∎

**(ii)** ρ_n irrational (e.g. √2/(2n)): *X is itself a separable G-space, but has Properties B and C.*
If (N,m) were as in Theorem 1, then N ≠ ∅ is open and symmetric in K, {t ∈ [0,1) : δ_t ∈ N} is open and nonempty, and contains some b_n. By (a) with φ = δ_{b_n}, r = ρ_n (rφ = δ_{a_n} ∈ K): m(δ_{b_n}) = |ρ_n| m(δ_{a_n}), so |ρ_n| is rational, a contradiction. So the existence of a G-space M-ideal alone does not decide the question, and the weight m cannot be omitted.

## 7. Checks and remaining uncertainty

- `check_example.py` builds the map F on a finite truncation of example (i) (six relations, some b_n placed inside the transition intervals), and tests random pairs: no violation of ⌊‖x−y‖⌋ = ⌊‖Fx−Fy‖⌋, F(x) satisfies the relations to rounding error, and distances do change. This only illustrates the easy direction, on a grid.
- (1)⇒(4) has been checked by hand only; no Lean proof. `draft.lean` contains the formal statement (with `sorry`).
- Property A (Question 4) is not characterized.
- Prior art: web searches and our repository/tracker lookup found no characterization beyond the reflexive case. GitHub search was partly rate-limited; Zenodo, the Palomar registry and citation indexes could not be opened; Šemrl's article was not opened.

## References
- R. Wang, L. Tang, J. Luo, arXiv:2611.09463. — P. Šemrl, J. Funct. Anal. 280 (2021) 108961.
- J. Balogh, M. Walters, A. Zsák, arXiv:2409.04237. — P. Šemrl, J. Väisälä, J. Funct. Anal. 198 (2003) 268–278.
- P. Harmand, D. Werner, W. Werner, *M-ideals in Banach spaces and Banach algebras*, LNM 1547 (cited from memory for the 3-ball theorem).
