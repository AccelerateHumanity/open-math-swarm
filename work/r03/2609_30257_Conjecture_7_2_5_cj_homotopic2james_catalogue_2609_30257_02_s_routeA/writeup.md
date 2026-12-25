# Q_infty is Omega Sigma CP^infty as a weak H-group (Conjecture 7.2.5 of arXiv:2609.30257)

**Source.** T. Gonzales, T. Le, C. Lowen, *A quasisymmetric analog of Grassmannian Schubert varieties*, arXiv:2609.30257, Conjecture 7.2.5.

**Statement (verbatim up to notation).** Q_infty is isomorphic to Omega Sigma CP^infty as a group object in the weak homotopy category. In particular, Q_infty and Omega Sigma CP^infty are homotopy equivalent as topological spaces.

**Verdict.** True; a complete proof follows. It has not been refereed and is not formalized. This folder was assigned the search for a counterexample; the proof shows that none exists.

## 0. Conventions and what is used

Definition 7.1.6 of the paper: objects are well-pointed spaces homotopy equivalent to CW complexes; morphisms are pointed maps up to pointed weak homotopy (f1 ~ f2 if f1 h, f2 h are pointed homotopic for every pointed h: Z -> X, Z a finite CW complex). A weak H-group is a group object there. All maps and homotopies below are pointed, basepoints of CW complexes are vertices, [K,Y] is the set of pointed homotopy classes, 1 is the constant class.

If K is a finite CW complex, weakly homotopic maps K -> Y are homotopic (take h = id). So [K,Y] = Hom(K,Y) in the weak homotopy category, and for a weak H-group Y:

(0.1) K |-> [K,Y] is a contravariant functor from finite pointed CW complexes to groups, with neutral element 1.

Used from the paper, for Y = Q_infty:

* (P1) Q_infty is a simply connected weak H-group of the homotopy type of a CW complex (Section 7.1).
* (P2) H_*(Q_infty;Z) = NSym as rings, for the Pontryagin product; for a snake s, a slither embedding X_s -> Q_infty induces psi_s, which maps the Z-basis [r_s(t)] of H_*(X_s) to the ribbon functions R_t, t running over the binary substrings of s together with epsilon (Theorems 4.3.11, 4.3.12, 7.2.1).
* (P3) All slither embeddings of a given X_s in Q_infty are homotopic (Section 7.1).
* (P4) X_s = CP^n for s = 0^{n-1}, n >= 1 (the matroid x0^{n-1}y is U_{1,n+1}, its polytope a unimodular n-simplex; also stated after Conjecture 7.2.5), and the slither CP^{n-1} -> CP^n is the inclusion of a torus-invariant hyperplane.

Standard facts: the homotopy extension property (HEP) of CW pairs; the Puppe sequence; James's theorem; Whitehead's theorem.

## 1. Three lemmas

Let Y be any weak H-group. For k >= 0 put F_k(K) = [Sigma^k K, Y]. By (0.1) this is a group-valued functor on finite pointed CW complexes. For a subcomplex A of K the Puppe sequence

F_{k+1}(K) -> F_{k+1}(A) --delta--> F_k(K/A) -> F_k(K) -> F_k(A)

is exact as a sequence of pointed sets.

Let X be a finite pointed CW complex, m >= 0. For I in {1..m} let X^I in X^m be the subcomplex of points with x_i = * for i not in I. For a simplicial complex K on {1..m} (containing the empty set) let Z_K be the union of the X^I, I in K. For K = boundary of the full simplex, Z_K is the fat wedge FW_m, and X^m/FW_m is the smash power X^{^m}; let c_m: X^m -> X^{^m} be the collapse.

**Lemma 1.** For all k and every simplicial complex K:
(a) an element of F_k(Z_K) whose restriction to every X^I (I in K) is 1 is itself 1; hence, restrictions being homomorphisms, F_k(Z_K) -> prod_{I in K} F_k(X^I) is injective.
(b) F_k(X^m) -> F_k(FW_m) is surjective, for m >= 1.
(c) c_m^*: F_k(X^{^m}) -> F_k(X^m) has trivial kernel, for m >= 1.

*Proof.* First, (a) for K = boundary of the simplex on m vertices and F_k implies (b) for m and F_k. Let e be in F_k(FW_m), and e_j its restriction to the face D_j = {x_j = *}. Let d_j: D_j -> X^m be the inclusion and p_j: X^m -> D_j the projection replacing x_j by *. Put L_0 = 1 and

L_j = L_{j-1} . p_j^*( (d_j^* L_{j-1})^{-1} . e_j ),  j = 1..m.

Since p_j d_j = id, d_j^* L_j = e_j. If i < j and d_i^* L_{j-1} = e_i, then d_i^* L_j = e_i too: p_j maps D_i into D_i n D_j, and on D_i n D_j the element (d_j^* L_{j-1})^{-1} e_j restricts to (e_i|)^{-1}(e_j|) = 1, because e_i and e_j are both restrictions of e. So L_m restricts to e_j on every D_j, hence to e|X^I on every X^I with I a proper subset, and by (a) L_m restricts to e on FW_m.

Second, (b) for m and F_{k+1} implies (c) for m and F_k. If c_m^* b = 1 then b = delta(e) with e in F_{k+1}(FW_m), by exactness. By (b) e is a restriction from F_{k+1}(X^m), so delta(e) = 1.

Now prove (a) by induction on the number of simplices of K, for all k (and all m) simultaneously. If K = {empty set}, Z_K is a point. Otherwise let S be a maximal simplex of K, |S| = r >= 1, and K' = K \ {S}. Let a in F_k(Z_K) restrict to 1 on every X^I. By induction a restricts to 1 on Z_{K'}. Since Z_K/Z_{K'} = X^S/(fat wedge of X^S) = X^{^r}, a is the pullback of some b in F_k(X^{^r}). Restricting to X^S gives c_r^* b = 1. The boundary complex of S has fewer simplices than K, so (a) holds for it and F_{k+1}; hence (b) holds for r and F_{k+1}, and (c) for r and F_k. So b = 1 and a = 1. With (a) known for all K and k, (b) and (c) follow for all m, k. QED

Let J_m X be the m-th James filtration, q_m: X^m -> J_m X the quotient map, J_0 X = *, J_{-1} X empty. J_m X is a finite CW complex, J_{m-1}X a subcomplex, J_m X is the pushout of X^m <- FW_m -> J_{m-1}X, and J_m X/J_{m-1}X = X^{^m}, with q_m inducing c_m. (For m = 0 this quotient is S^0.)

**Lemma 2.** For all m, k >= 0 the homomorphism (q_m x q_k)^*: [J_m X x J_k X, Y] -> [X^m x X^k, Y] is injective. In particular (k = 0) q_m^* is injective.

*Proof.* For a finite nonempty down-closed subset S of N^2 let Z_S be the union of J_i X x J_j X, (i,j) in S. We show: if a in [Z_S,Y] pulls back to 1 on X^i x X^j for every (i,j) in S, then a = 1. For S = {(0,0)}, Z_S is a point. Otherwise remove a maximal (i,j), not (0,0), to get S'. By induction a|Z_{S'} = 1. As (J_i x J_j) n Z_{S'} = J_{i-1} x J_j u J_i x J_{j-1}, the quotient Z_S/Z_{S'} is X^{^i} ^ X^{^j} = X^{^(i+j)}, and X^i x X^j -> J_i x J_j -> X^{^(i+j)} is c_{i+j}. So a is the pullback of some b with c_{i+j}^* b = 1, hence b = 1 by Lemma 1(c), and a = 1.
Take S = {(i,j): i <= m, j <= k}: X^i x X^j -> J_i x J_j -> J_m x J_k factors through X^m x X^k (add basepoints), so an element that is 1 on X^m x X^k is 1 on every X^i x X^j. QED

**Lemma 3 (James extension for weak H-groups).** Let X be a CW complex that is an increasing union of finite pointed subcomplexes X_1 c X_2 c ..., and f: X -> Y a pointed map to a weak H-group. There is a pointed map g: JX -> Y with g|X weakly homotopic to f and with g(uv) = mu(g(u),g(v)) up to weak homotopy as maps JX x JX -> Y.

*Proof.* Let f_n = f|X_n. For any m let P_{m,n} in [X_n^m, Y] be the product, in this order, (f_n pr_1)(f_n pr_2)...(f_n pr_m).

*Step 1: for each n, m there is g_{m,n}: J_m X_n -> Y with q_m^* g_{m,n} = P_{m,n}.* Fix n; induct on m. For m = 0 take the constant map. Given g_{m-1,n}, compare on FW_m the restriction of P_{m,n} with the composite of FW_m -> J_{m-1}X_n and g_{m-1,n}. On the face D_j = X_n^{m-1} the first is the product of the f_n pr_i, i != j, since f_n pr_j is constant there, that is P_{m-1,n}; the second is q_{m-1}^* g_{m-1,n} = P_{m-1,n}. By Lemma 1(a) the two are homotopic on FW_m. By HEP some map X_n^m -> Y in the class P_{m,n} is strictly equal to the second one on FW_m. It and g_{m-1,n} define g_{m,n} on the pushout J_m X_n.

*Step 2: compatible choices.* We construct g_n: J_n X_n -> Y with q_n^* g_n = P_{n,n} and g_n = g_{n-1} on J_{n-1}X_{n-1}. Given g_{n-1}, the map g_{n,n} of Step 1 restricted to J_{n-1}X_{n-1} pulls back to X_{n-1}^{n-1} as P_{n-1,n-1}, the same as g_{n-1}. By Lemma 2 for X_{n-1} the two are homotopic, and by HEP for the pair (J_n X_n, J_{n-1}X_{n-1}) we can replace g_{n,n} by a homotopic g_n extending g_{n-1}.

The g_n define g: JX -> Y, as JX is the union of the subcomplexes J_n X_n with the colimit topology. On X_n in J_n X_n the class of g is the restriction of P_{n,n} to a factor, that is f_n. Every map from a finite complex to X has image in some X_n, so g|X is weakly homotopic to f.

*Step 3: products.* A map from a finite complex to JX x JX has image in J_n X_n x J_n X_n for some n, so it is enough to compare the two maps on this finite complex, and by Lemma 2 after pulling back to X_n^n x X_n^n = X_n^{2n}. The map (u,v) |-> g(uv) becomes the restriction of g to J_{2n}X_n composed with q_{2n}. Now J_{2n}X_n lies in J_{2n}X_{2n}, where g pulls back to P_{2n,2n}, so we get P_{2n,n}. The map mu(g(u),g(v)) becomes the product in [X_n^{2n},Y] of the pullbacks of P_{n,n} along the first n and the last n coordinates; by associativity in this group it is also P_{2n,n}. QED

## 2. Proof of the conjecture

Let Y = Q_infty, X = CP^infty with X_n = CP^n.

*The map f.* Let f'_n: CP^n -> Q_infty be a slither embedding of the snake 0^{n-1} (P4), pointed (Q_infty is path-connected and CP^n well-pointed). The slither CP^{n-1} -> CP^n followed by f'_n is again a slither embedding, so by (P3) it is homotopic to f'_{n-1}, also as pointed maps since Q_infty is simply connected; and it is a linear embedding, hence homotopic in CP^n to the standard inclusion. So f'_n|CP^{n-1} is homotopic to f'_{n-1}, and by HEP we can choose inductively f_n homotopic to f'_n with f_n|CP^{n-1} = f_{n-1}. They define f: CP^infty -> Q_infty.

*Homology of f.* H_{2i}(CP^n) = Z for i <= n. By (P2) f_{n*} maps its basis element to R_t with t the only extended substring of 0^{n-1} of the right degree: t = 0^{i-1} for i >= 1. So H_{2i}(CP^infty) has a generator beta_i with f_* beta_i = R_{0^{i-1}} =: H_i, the ribbon function of a single row of length i (i >= 1).

*The map g.* Lemma 3 gives g: J CP^infty -> Q_infty, multiplicative up to weak homotopy, with g|CP^infty weakly homotopic to f. Weakly homotopic maps agree on homology, so g_* is a ring homomorphism for the Pontryagin products, with g_* beta_i = H_i. As H_*(CP^infty) is free, H_*(J CP^infty) is the tensor algebra on H~_*(CP^infty), that is the free ring Z<beta_1, beta_2, ...>. And NSym = Z<H_1, H_2, ...> is free on the H_i. (Directly: from R_s R_t = R_{s0t} + R_{s1t}, the product H_{a_1}...H_{a_l} is R_{0^{a_1 - 1} 1 0^{a_2 - 1} 1 ... 1 0^{a_l - 1}} plus ribbon functions whose binary string has fewer letters 1; so these products are unitriangular over the ribbon basis.) Therefore g_* is an isomorphism.

*Conclusion.* J CP^infty has cells only in even dimensions and one vertex, so it is simply connected; so is Q_infty. Both have the homotopy type of CW complexes. By Whitehead's theorem g is a homotopy equivalence, and a pointed one because both spaces are well-pointed. So g is an isomorphism in the weak homotopy category, and it commutes with the multiplications there. An isomorphism that respects multiplication is an isomorphism of group objects.

By James's theorem, for a connected (countable) CW complex X the canonical map from JX to the Moore loops on Sigma X is a homomorphism of monoids and a homotopy equivalence, so J CP^infty = Omega Sigma CP^infty as H-spaces, hence also as weak H-groups. Therefore Q_infty = Omega Sigma CP^infty as weak H-groups. **QED**

## 3. Remarks

* The step left open by the authors, making the m copies of (P^n)^{m-1} in (P^n)^m agree and then passing to the limit, is Lemma 1(a) with HEP, and Lemma 2 for the limit. Only the group structure on [K, Q_infty] for finite K is used. No strict unit, no classifying space and no lim^1 argument is needed.
* Lemma 3 holds for every weak H-group. The map g is unique up to weak homotopy by Lemma 2: any weakly multiplicative g' with g'|X weakly homotopic to f pulls back to P_{m,n} on X_n^m.

## 4. Checks

`check.py` (needs sympy) confirms in degrees 1 to 7 that the products of the H_i form a Z-basis of NSym (determinant 1 or -1), and tests the lifting formula of Lemma 1(b) on random data in the nonabelian example F(X^I) = pointed maps X^I -> S_3. These are sanity checks and not part of the proof.

## 5. Uncertainty and prior art

* The proof relies on (P1)-(P4) as proved in the source; those proofs were not re-derived here.
* No formal proof: Mathlib was not used, and a Lean statement would first need the toric varieties X_s, Q_infty and the James construction.
* Prior art: no proof was found by our tracker and GitHub lookup or by four web searches. The Open Math Agents statement for this paper, as merged and in pull requests 168777 and 208739, is Proposition 2.4.1, not this conjecture. The other pull requests that name the paper (209708, 144460, 188590, 188653, 203028) were not opened. Zenodo, Palomar and Semantic Scholar could not be searched.

## References

* T. Gonzales, T. Le, C. Lowen, arXiv:2609.30257 (read: Sections 2.4, 3.1, 3.3, 4.3 and 7 in the relevant parts).
* I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955) (classical, cited from memory).
* A. Baker, B. Richter, *Quasisymmetric functions from a topological point of view*, Math. Scand. 103 (2008) (cited through the source).
