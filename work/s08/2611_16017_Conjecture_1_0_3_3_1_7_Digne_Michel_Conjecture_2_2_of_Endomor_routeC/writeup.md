# Good roots of the full twist are conjugate (Digne-Michel), twisted case included

**Source.** arXiv:2611.16017, Conjecture 1.0.3 = 3.1.7, attributed there to Digne-Michel, *Endomorphisms of Deligne-Lusztig varieties*, Conjecture 2.2.

**Verdict.** Claimed proof, for every finite Coxeter group and every diagram automorphism. This is a paper proof; Lean has only the statement (definitions taken from route B's draft after checking them), the square-root identity of Step 1 and Lemma 2 (`draft.lean`, compiled, with one `sorry` for the main theorem). It has had no outside referee.

**Relation to the parallel folders.** The folders `_routeA` and `_routeB` contain other proofs of the same theorem, written at the same time. The argument here was found before those files were read. Steps 0-5 are close in spirit to route A (same square-root trick and folding, a different deformation); route B is topological. Section 4 (all roots, by a lattice argument) is not in either.

## 1. Statement

(W,S) is a finite Coxeter system with N reflections, Br its Artin group, Br+ the positive monoid, **w** in Br the canonical lift of w, w0 the longest element, FT = **w0**^2, delta an automorphism of W preserving S. Put l(x delta^j) = l(x). For d >= 1, c delta (c in W) is a *root* if (**c** delta)^d = FT delta^d in Br x| <delta>, and a *good root* if also l((c delta)^i) = i l(c) for 1 <= i <= floor(d/2).

**Theorem 1.** If c delta and c' delta are good roots for the same d, then g **c** delta(g)^-1 = **c'** for some g in Br, i.e. g(**c** delta)g^-1 = **c'** delta.

Known before: delta = 1 (Bessis, Thm 12.4(ii), as quoted in the source).

## 2. Standard facts used

(M) If l(uv) = l(u)+l(v) then **uv** = **u** **v** (Matsumoto). Length gives a delta-invariant homomorphism Br -> Z.

(V) V is the real geometric representation, C the open chamber. Diagram automorphisms permute the simple roots, so act on V isometrically and preserve C. l(w) is the number of root hyperplanes separating C and wC. Let iota be conjugation by w0, a diagram automorphism; it commutes with all diagram automorphisms, and w0 iota = -1 on V.

(F) *Folding* (Steinberg). For a diagram automorphism tau, W^tau is a finite Coxeter group with simple reflections t_J = longest element of W_J, J running over the tau-orbits on S; its longest element is w0. For u,v in W^tau, l_W(uv) = l_W(u)+l_W(v) iff the same holds for the length of W^tau. So **t_J** -> **t_J** defines a homomorphism Br(W^tau) -> Br(W) sending canonical lifts to canonical lifts, with tau-fixed image. (Injectivity is not needed.) A diagram automorphism of W commuting with tau induces one of (W^tau, {t_J}).

(L) *Lemma.* Let s in S, let delta be a diagram automorphism and l(s c delta(s)) = l(c). Then the lifts of c and s c delta(s) are delta-conjugate by **s** or **s**^-1.
*Proof.* If l(sc) < l(c), write c = s c1; then s c delta(s) = c1 delta(s) with lengths adding, so its lift is **c1** delta(**s**) = **s**^-1 **c** delta(**s**). If l(sc) > l(c) and l(c delta(s)) < l(c), write c = c2 delta(s); then s c delta(s) = s c2 with lengths adding, and its lift is **s** **c** delta(**s**)^-1. If both lengths go up, then l(s c delta(s)) = l(c) forces sc = c delta(s) by the exchange condition, so s c delta(s) = c. QED

## 3. Proof of Theorem 1

Assume N > 0. Comparing lengths in Br, a root satisfies d l(c) = 2N. Since l(c) <= N, d >= 2.

### Step 0. The core statement

**Proposition A.** Let (W,S) be a finite Coxeter system, delta a diagram automorphism, k >= 1, and c, c' in W such that the products c delta(c) ... delta^{k-1}(c) and c' delta(c') ... delta^{k-1}(c') both equal w0 with lengths adding. Then **c** and **c'** are delta-conjugate in Br, by an element of the image of Br(W^tau), tau = iota delta^k.

### Step 1. Theorem 1 follows from Proposition A

*d = 2k.* Goodness for i = k gives l((c delta)^k) = k l(c) = N, so c delta(c) ... delta^{k-1}(c) = w0 with lengths adding. Apply Proposition A.

*d = 2q+1, q >= 1.* Let sigma = delta^d and x = c delta. In W x| <delta>, x^d = sigma, so x commutes with sigma; hence sigma(c) = c, and likewise sigma(c') = c'. Let W1 = W^sigma. On W1 the automorphism delta^d is trivial, so in W1 x| Aut(W1,S1) we have x^d = 1. The element z = w0 iota is central there and z^2 = 1. Put y = x^-q z. Then
 y^2 = x^-2q = x, and y^d = y (y^2)^q = y x^q = z.
Write y = e delta', delta' = iota delta^-q, e in W1. By goodness for i = q, l(x^q) = q l(c), so l(e) = N - q l(c) = N - 2qN/d = N/d. As y^d = w0 iota has length N = d l(e) and length is subadditive, all products e delta'(e) ... delta'^{i-1}(e), i <= d, are length-additive, and for i = d the product is w0. By (F) this also holds for the length of W1. As d >= 2, i = 2 gives **e** delta'(**e**) = **c** in Br(W1), and also in Br(W).
Do the same for c', getting e'. Proposition A for (W1, delta', k = d) gives g with g **e** delta'(g)^-1 = **e'**. On W1, delta'^2 = delta^-2q = delta. So
 **c'** = **e'** delta'(**e'**) = g **e** delta'(g)^-1 delta'(g) delta'(**e**) delta'^2(g)^-1 = g **c** delta(g)^-1
in Br(W1). Map to Br(W). QED

### Step 2. Reduction of Proposition A to x^k = -1

Let x = c delta; then x^k = w0 delta^k in W x| Aut(W,S). Both x and delta commute with w0 delta^k, so c does too, and conjugation by w0 delta^k on W is tau = iota delta^k. So c, and likewise c', lies in W^tau. By (F) we may replace (W,S) by (W^tau, {t_J}), with its own geometric representation V; the hypothesis is preserved. Now iota delta^k acts trivially on S (iota for the new W is again conjugation by w0), hence on V, and x^k = w0 delta^k = w0 iota = -1 on V. Likewise x'^k = -1 for x' = c' delta. N now denotes the number of reflections of the new W, and l(c) = l(c') = N/k. If k = 1, then c = c' = w0. Let k >= 2 and zeta = e^{i pi/k}, which is not real.

For v in V and a root alpha put a_i = <x^i v, alpha>; so a_{i+k} = -a_i. If v is regular (on no root hyperplane), no a_i is 0, since x permutes the hyperplanes. The number of sign changes a_i -> a_{i+1}, 0 <= i < k, is odd. For v in the chamber gC, summing over the N hyperplanes gives
 (1) sum_alpha #(sign changes) = sum_{i<k} #{hyperplanes separating x^i gC and x^{i+1} gC} = k l(c_g), where c_g = g^-1 c delta(g), g^-1 x g = c_g delta.
Call v *tight* (for x) if it is regular and every alpha has exactly one sign change per half period. By (1),
 (2) v in gC is tight iff l(c_g) = N/k. In particular all points of C are tight.

**Wall crossing.** Let v_t be a path in V that is regular except at finitely many times, is at those times on exactly one hyperplane, and is tight at all regular times. If it starts in gC and ends in hC, then **c_g** and **c_h** are delta-conjugate in Br. Indeed at each such time the chamber stays the same or changes from gC to gsC with s in S; then c_{gs} = s c_g delta(s), both lengths are N/k by (2), and (L) applies.

### Step 3. Moving v to the eigenplane

**Lemma 2.** If v is tight, s >= 0 and v + s x v (or v + s x^-1 v) is regular, then it is tight.
*Proof.* After changing the sign of alpha there is r with a_r, ..., a_{r+k-1} > 0. Let b_i = a_i + s a_{i+1}, which is again antiperiodic and nowhere 0. Then b_r, ..., b_{r+k-2} > 0. If b_{r-1} < 0, then b_{r+k-1} > 0 and b is positive on r..r+k-1. If b_{r-1} > 0, then b is positive on r-1..r+k-2. For x^-1 reverse the order. QED

Write v = sum of v_j, v_j the component of v in V_C for the eigenvalue zeta^j of x, j odd mod 2k. Let p(v) = v_1 + v_{-1} = 2 Re v_1.

**Lemma 3.** If v is tight then <v_1, alpha> is nonzero for every root alpha.
*Proof.* <v_1, alpha> = (1/2k) sum_{i mod 2k} a_i zeta^-i = (1/k) sum_{i=r}^{r+k-1} a_i zeta^-i, as a_i zeta^-i has period k. Take r as above. After multiplication by zeta^r the terms are a_{r+j} e^{-i pi j/k}, 0 <= j <= k-1. For j >= 1 they have negative imaginary part, and k >= 2, so the sum is not 0. QED

So V(x,zeta) = ker(x - zeta) contains regular vectors (vectors of V_C on no complexified root hyperplane). Also, for each alpha the linear form v -> <p(v), alpha> is not zero: otherwise 0 = <p(x^i v), alpha> = 2 Re(zeta^i <v_1, alpha>) for i = 0, 1 and v in C, impossible since zeta is not real.

Let T = (1 + x^-1/2)(1 + x/2). It is invertible, commutes with x, and acts on the zeta^j-eigenspace as |1 + zeta^j/2|^2 = 5/4 + cos(pi j/k), whose largest value lambda occurs exactly for j = 1 and -1. So lambda^-n T^n v -> p(v). Join v, (1 + x/2)v, Tv, ..., T^n v by the segments (1 + s x)u and (1 + s x^-1)u, 0 <= s <= 1/2. Every point of this path is A_t v with A_t invertible, piecewise smooth in t. For v in C outside a null set:
- the path avoids all intersections of two distinct hyperplanes (the bad v lie in the union over t of A_t^-1(codimension 2 subspace), a null set);
- all T^n v and all (1 + x/2)T^n v are regular (countably many conditions), so on each segment each <., alpha> is linear in s and not identically 0, giving finitely many crossings;
- p(v) is regular.
For large n, T^n v lies in the chamber gC of p(v). By Lemma 2 applied from the starting point of each segment, all regular points of the path are tight. By wall crossing, **c** is delta-conjugate to **c_g**, where gC contains p(v) = 2 Re z with z = v_1 in V(x,zeta) regular.

Do the same for x': **c'** is delta-conjugate to **c'_{g'}**, where g'C contains 2 Re z' with z' in V(x',zeta) regular.

### Step 4. Springer's theorem for the coset

**Lemma 4** (Springer 1974, Thm 6.4). There is h in W with h^-1 x h = x'.
*Proof.* Choose homogeneous basic invariants f_1..f_n of W on V_C with f_i(delta v) = eps_i f_i(v), d_i = deg f_i (possible, as delta has finite order), and pi = (f_i): V_C -> C^n, a finite map whose fibres are the W-orbits. Let L be the coordinate subspace {y_i = 0 whenever zeta^{d_i} is not eps_i}. Then v is in pi^-1(L) iff pi(zeta v) = pi(delta v), iff zeta v = w delta v for some w in W; so pi^-1(L) is the union of the subspaces V(w delta, zeta). W acts transitively on the irreducible components of pi^-1(L) and each maps onto L (pi is the quotient by the finite group W and L is irreducible). The regular vector z lies in V(w delta, zeta) only if w delta z = x z, i.e. w delta = x, as W acts freely on regular vectors. So V(x,zeta) is a component and maps onto L. Hence there is h in W with h z' in V(x,zeta). Then x h z' = zeta h z' = h x' z', so h^-1 x h and x' agree on the regular vector z'; both are in W delta, so they are equal. QED

### Step 5. Connecting inside the eigenspace

E = V(x,zeta) minus the root hyperplanes contains z and hz'. It is the complement of finitely many proper complex hyperplanes in a complex vector space, so it is path connected. Join z to hz' by a polygonal path z_t in E. For a root alpha let e_t = <z_t, alpha>, which is nonzero; the sequence of 2 Re z_t is a_i = 2 Re(zeta^i e_t). The arguments of zeta^i e_t advance by pi/k. So among k consecutive indices at most one has argument within less than pi/2k of the imaginary axis; all other |a_i| are at least eta := min over t and alpha of 2|e_t| sin(pi/2k) > 0. Let q in V with |<x^i q, alpha>| < eta for all i and alpha. The sequence of 2 Re z_t + q keeps the signs of all entries of size >= eta. An exceptional entry stands between two entries that are not exceptional and have opposite signs (k >= 2), so whatever its sign, provided it is nonzero, it causes one sign change in total there. So 2 Re z_t + q is tight whenever it is regular.

For almost every small q the path 2 Re z_t + q avoids all intersections of two distinct hyperplanes (dimension count), has regular vertices, hence finitely many crossings, and its ends are in the chambers of 2 Re z and 2 Re hz', namely gC and hg'C. By wall crossing **c_g** is delta-conjugate to **c_{hg'}**. Finally c_{hg'} delta = g'^-1 h^-1 x h g' = g'^-1 x' g' = c'_{g'} delta. So

 **c** ~ **c_g** ~ **c_{hg'}** = **c'_{g'}** ~ **c'**. This proves Proposition A and Theorem 1. QED

The proof is needed in this form because good roots may not have minimal length in their W-class: for W = A1 x A1, delta the swap, d = 2, w0 delta is W-conjugate to delta.

## 4. All roots, not only good ones

**Theorem 2.** Let b be any element of Br (not necessarily a lift) with (b delta)^d = FT delta^d. If d >= 2, then b delta is conjugate under Br to a good root **s** delta, s in W. So for fixed d and delta all such b delta are conjugate under Br.

For b a lift of an element of W the first assertion is [BM97, 3.17 and 6.8], quoted as Theorem 3.1.6 in the source. The argument below is short; it may be known.

*Proof.* For g, h in Br let g <= h mean g^-1 h in Br+. This is a lattice order (Brieskorn-Saito, Deligne), invariant under left multiplication, under delta, and under right multiplication by D = **w0**, since D normalizes Br+. Let F be the set of nondecreasing maps f: (1/d)Z -> Br with f(t+1) = f(t)D. Pointwise joins of elements of F are in F. Define (phi f)(t) = b delta(f(t - 2/d)). This is an automorphism of the ordered set F, and
 (phi^d f)(t) = FT delta^d(f(t-2)) = FT delta^d(f(t)) D^-2 = delta^d(f(t)),
so phi has finite order. F is not empty: take f(t) = D^floor(t). The join f of a phi-orbit is fixed by phi, so
 b delta(f(t - 2/d)) = f(t), and delta^d(f(t)) = f(t).
Let h = f(-2/d). Then h <= f(0) <= f(1 - 2/d) = hD, since 0 <= 1 - 2/d. So h^-1 f(0) = h^-1 b delta(h) lies between 1 and D, i.e. it is **s** with s in W, and h^-1 (b delta) h = **s** delta. Its d-th power is h^-1 FT delta^d h = FT delta^d, because delta^d(h) = h. For 1 <= i <= d/2, (**s** delta)^i = h^-1 f((i-1)2/d) delta^i, and h <= f((i-1)2/d) = f(-2/d + 2i/d) <= hD. So the positive element **s** delta(**s**) ... delta^{i-1}(**s**) divides D, hence is the lift of an element of W, and lengths add. So s delta is a good root. The last assertion follows from Theorem 1; for d = 1, b = FT is the only solution. QED

## 5. Computer checks (not part of the proof)

- `verify.py` (output in `verify_output.txt`): lists all good roots by brute force, applies Steps 1 and 2, joins the resulting elements by single conjugations by the t_J, and then checks g **c** delta(g)^-1 = **c'** in Br(W) by Garside normal forms. All good roots were conjugated to the first one for every d in: A1-A5, 2A2-2A5, B3, H3, 2I2(4,5,6,8), D4, 2D4, 3D4, D5, 2D5, F4, 2F4, and 12 products with permuted factors. Conjugations by the t_J that keep the length sufficed in every case.
- `verify_lattice.py` (output in `verify_lattice_output.txt`): applies the proof of Theorem 2 to random conjugates of roots, with meets in place of joins. A first run failed on 2D4 because the test conjugated by elements not commuting with delta^d; such conjugates are not roots of FT. After restricting to elements commuting with delta^d, and asserting the root equation, all cases listed in the output passed.

## 6. What remains uncertain

- No outside expert has read the proof. The geometric part is not formalized.
- Standard facts (M), (V), (F), the lattice property, and the theorem on invariants are cited, not proved. Springer 1974, Steinberg 1968, Digne-Michel 2006, Broue-Michel 1997 and Bessis were not opened; they are cited from knowledge or through arXiv:2611.16017.
- Novelty: three web searches found no proof for twisted delta. GitHub issue search was partly refused (rate limit); Zenodo, the Palomar registry and Semantic Scholar were not reachable.

## References

- arXiv:2611.16017.
- F. Digne, J. Michel, Endomorphisms of Deligne-Lusztig varieties, Nagoya Math. J. 183 (2006); Parabolic Deligne-Lusztig varieties, arXiv:1110.4863.
- M. Broue, J. Michel, Sur certains elements reguliers des groupes de Weyl et les varietes de Deligne-Lusztig associees (1997).
- D. Bessis, Finite complex reflection arrangements are K(pi,1), arXiv:math/0610777.
- T. A. Springer, Regular elements of finite reflection groups, Invent. Math. 25 (1974).
- R. Steinberg, Endomorphisms of linear algebraic groups (1968).
- E. Brieskorn, K. Saito, Artin-Gruppen und Coxeter-Gruppen (1972); P. Deligne, Les immeubles des groupes de tresses generalises (1972).
- X. He, S. Nie, Minimal length elements of finite Coxeter groups, arXiv:1108.0282 (related method, not used).
