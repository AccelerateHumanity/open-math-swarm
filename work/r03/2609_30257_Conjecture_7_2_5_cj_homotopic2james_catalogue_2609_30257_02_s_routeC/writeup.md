# The space Q_infinity of Gonzales–Le–Lowen is the James construction on CP^infinity

**Source.** T. Gonzales, T. Le, C. Lowen, *A quasisymmetric analog of Grassmannian Schubert varieties*, arXiv:2609.30257v1, Conjecture 7.2.5.

**Statement.** "Q_∞ is isomorphic to ΩΣCP^∞ as a group object in the weak homotopy category. In particular, Q_∞ and ΩΣCP^∞ are homotopy equivalent as topological spaces."

**Verdict.** The conjecture is true. A complete proof follows. It carries out the strategy suggested by the authors after the conjecture; the gluing step they leave open is Lemma 1 below. The proof has not been formalized or externally refereed.

## 0. Conventions and what is taken from the paper

The *weak homotopy category* W (Def. 7.1.6) has as objects well-pointed spaces of the homotopy type of a CW complex, and as morphisms pointed maps up to pointed weak homotopy: f1 ~ f2 if f1 g ≃ f2 g for every pointed g: Z → X with Z a finite CW complex. A weak H-group is a group object of W.

All complexes are pointed at a vertex. [K,Y] denotes pointed homotopy classes. For finite K, Hom_W(K,Y) = [K,Y] (take Z = K, g = id). So if Y is a weak H-group, [K,Y] is a group, naturally in the finite complex K. The trivial element 1 is the class of the constant map. If Y is simply connected, [K,Y] is also the set of free homotopy classes, for K connected.

Facts used from the paper, with Y = Q_∞, X_s the variety of a snake den s, and P^n = CP^n:

* (P1) Y is a simply connected weak H-group (Prop. 7.1.11).
* (P2) All slither embeddings X_s → Y of a given den are homotopic, and the composite of a slither morphism X_s → X_{s'} with a slither embedding X_{s'} → Y is a slither embedding (Section 7.1, via Cor. 4.3.9).
* (P3) H_*(Y;Z) = NSym as a ring for the Pontryagin product, and for a snake s a slither embedding sends [X_s] to the noncommutative ribbon function R_s (Thms 7.2.1, 4.3.12).

## 1. The gluing lemma

Let A and X be finite complexes, n ≥ 0, K = A × X^n. For 1 ≤ i ≤ n let F_i ⊂ K be the i-th *face*, where the i-th X-coordinate is the basepoint; F_i ≅ A × X^{n-1}. For 0 ≤ k ≤ n let V_k = V_k(n) = F_1 ∪ … ∪ F_k, with V_0 the basepoint. Let Y be a weak H-group and let G_j(L) = [Σ^j L, Y] for j ≥ 0 (reduced suspension). These are groups, natural in the finite complex L.

**Lemma 1.** For all j ≥ 0, n ≥ 0 and 1 ≤ k ≤ n:

* (I_k) an element of G_j(V_k(n)) which restricts trivially to F_1, …, F_k is trivial; hence two elements of G_j(V_k(n)) that agree on F_1, …, F_k are equal;
* (S_k) the restriction G_j(A × X^n) → G_j(V_k(n)) is surjective.

*Proof.* The second half of (I_k) follows from the first by applying it to h = u v^{-1}. We use induction on k, for all j and n at once.

*(I_k) implies (S_k).* Let r_i: K → F_i replace the i-th X-coordinate by the basepoint. It is a retraction, and r_i(F_l) ⊂ F_l ∩ F_i. Given u in G_j(V_k), we construct a_i in G_j(K) for i = 0, …, k such that w_i = u·(a_i|V_k)^{-1} is trivial on F_1, …, F_i. Put a_0 = 1. Given a_i with i < k, let c = r_{i+1}^*(w_i|F_{i+1}) in G_j(K) and a_{i+1} = c a_i. Then w_{i+1} = w_i·(c|V_k)^{-1}. On F_{i+1}, c equals w_i, so w_{i+1} is trivial there. On F_l with l ≤ i, w_i is trivial, and c|F_l is pulled back from w_i|(F_l ∩ F_{i+1}), which is trivial because w_i|F_l is. So w_{i+1} is trivial on F_l too. Finally w_k is trivial on F_1, …, F_k, hence trivial by (I_k), so u = a_k|V_k.

*(I_1)* is a tautology, since V_1 = F_1.

*(I_k) and (S_k) imply (I_{k+1}).* Let h in G_j(V_{k+1}(n)) be trivial on F_1, …, F_{k+1}, where k+1 ≤ n. By (I_k), h is trivial on V_k. By the homotopy extension property h = p^*h' for some h' in G_j(V_{k+1}/V_k), where p is the quotient map. Under F_{k+1} ≅ A × X^{n-1}, the subcomplex F_{k+1} ∩ V_k is V := V_k(n-1), and V_{k+1}/V_k = F_{k+1}/V. The restriction of h to F_{k+1} is the pullback of h' along F_{k+1} → F_{k+1}/V. So it is enough that

G_j(F_{k+1}/V) → G_j(F_{k+1}) has trivial kernel.

By the Puppe sequence, every element of this kernel is in the image of δ: G_{j+1}(V) → G_j(F_{k+1}/V), and δ is trivial on the image of G_{j+1}(F_{k+1}) → G_{j+1}(V). That last map is surjective by (S_k) for (j+1, n-1). So the kernel is trivial, h' = 1 and h = 1. ∎

**Corollary 2.** Let FW_n = V_n be the fat wedge of X^n (all points with some coordinate the basepoint), n ≥ 1. The map G_0((A×X^n)/(A×FW_n)) → G_0(A×X^n) has trivial kernel.

*Proof.* A×FW_n = V_n(n). Use the Puppe sequence again, with (S_n) for j = 1. ∎

## 2. Extension over the James construction

J_mX is the space of words of length ≤ m in X with the basepoint as identity; q_m: X^m → J_mX is the quotient map. J_mX is the pushout of X^m ⊃ FW_m → J_{m-1}X, where the second map is cellular. So for X a finite complex J_mX is a finite complex and J_{m-1}X a subcomplex. Also J_0X = pt, J_1X = X.

**Lemma 3.** Let A, X be finite complexes and Y a weak H-group. Then (id × q_m)^*: [A × J_mX, Y] → [A × X^m, Y] is injective.

*Proof.* It is a homomorphism of groups, so we show that the kernel is trivial, by induction on m; m = 0 is clear. Let h be in the kernel. The composite A×X^{m-1} → A×X^m → A×J_mX, the first map inserting the basepoint in the last coordinate, equals id×q_{m-1} followed by the inclusion. So h|A×J_{m-1}X is in the kernel for m-1, hence trivial, and h comes from some h' in [(A×J_mX)/(A×J_{m-1}X), Y]. By the pushout description (id × q_m is a quotient map, the spaces being compact Hausdorff) this quotient is (A×X^m)/(A×FW_m). The pullback of h' to A×X^m is (id×q_m)^*h = 1, so h' = 1 by Corollary 2. ∎

Consequently (q_m × q_k)^*: [J_mX × J_kX, Y] → [X^{m+k}, Y] is injective: use Lemma 3 with A = J_mX, and then with A = X^k and the factors exchanged.

For a class f in [X,Y] let P_m(f) = pr_1^*f · pr_2^*f ⋯ pr_m^*f in the group [X^m,Y].

**Lemma 4.** Let X be a finite complex, f in [X,Y]. There is a unique F_m = F_m(f) in [J_mX,Y] with q_m^*F_m = P_m(f). It satisfies:

1. F_1 = f and F_m|J_{m-1}X = F_{m-1};
2. if X' ⊂ X is a subcomplex, then F_m(f)|J_mX' = F_m(f|X');
3. if c: J_mX × J_kX → J_{m+k}X is concatenation, then c^*F_{m+k} = pr_1^*F_m · pr_2^*F_k.

*Proof.* Uniqueness is Lemma 3 with A = pt.

Existence, by induction on m; m = 0 is trivial. Let φ: J_{m-1}X → Y represent F_{m-1}, let π: X^m → Y represent P_m(f), and let d: FW_m → J_{m-1}X be the attaching map. On each face F_i ≅ X^{m-1}, d is q_{m-1}, so φd restricts to P_{m-1}(f). The class π also restricts to P_{m-1}(f), because pr_i is constant on F_i and the constant map is the unit of the group. By (I_m) of Lemma 1 (j = 0, A = pt, k = n = m), φd ≃ π|FW_m. By the homotopy extension property we may change π within its homotopy class so that π|FW_m = φd strictly. Then π and φ glue to a map on the pushout J_mX, whose class F_m satisfies q_m^*F_m = P_m(f) and F_m|J_{m-1}X = F_{m-1}. This proves existence and (1).

(2) Both sides pull back to P_m(f|X') under q_m: X'^m → J_mX'; use uniqueness.

(3) Both sides pull back along q_m × q_k to P_{m+k}(f): for the left side c(q_m × q_k) = q_{m+k}, and for the right side pr_1^*P_m(f)·pr_2^*P_k(f) = P_{m+k}(f) by associativity. Now use injectivity of (q_m × q_k)^*. ∎

**Proposition 5.** Let X be the union of finite connected subcomplexes X_1 ⊂ X_2 ⊂ …, Y a weak H-group, and f_n in [X_n,Y] classes with f_{n+1}|X_n = f_n. There is a pointed map F: JX → Y with F|X_n ≃ f_n for all n, and F∘c is weakly homotopic to μ∘(F×F), where c is the multiplication of JX.

*Proof.* JX is the union of the finite subcomplexes K_n = J_nX_n. Let φ_n = F_n(f_n) in [K_n,Y]. By Lemma 4 (1) and (2), φ_{n+1}|K_n = φ_n: restrict first to J_nX_{n+1}, then to J_nX_n. By homotopy extension we choose representatives successively that agree strictly, and get F on the union. On X_n = J_1X_n it is f_n. Let g: Z → JX × JX with Z a finite complex. Its image lies in K_n × K_n for some n. On K_n × K_n, the map F∘c is the restriction of F_{2n}(f_{2n}) along K_n × K_n → J_{2n}X_n ⊂ K_{2n}, which is c^*F_{2n}(f_n) by Lemma 4 (2). By Lemma 4 (3) this is pr_1^*φ_n · pr_2^*φ_n, i.e. the class of μ∘(F×F). So the two composites with g are homotopic. ∎

(Remark. F is unique up to weak homotopy: any weakly multiplicative F' with the same restrictions to the X_n pulls back to P_m(f_n) on X_n^m, so agrees with F on J_mX_n by Lemma 3.)

## 3. Proof of the conjecture

Let Y = Q_∞.

**The maps P^n → Y.** For n ≥ 1 the snake with binary string 0^{n-1} is obtained from U_{1,2} by n-1 parallel extensions. So it is the matroid U_{1,n+1}; its base polytope is the standard n-simplex and its variety is P^n. The slither word x0^{n-1}yℓ (add a loop) gives a slither morphism from x0^{n-1}y to x0^n y, which is a coordinate embedding P^n ⊂ P^{n+1}. Let f_n in [P^n,Y] be the class of a slither embedding (free and pointed classes agree since Y is simply connected). By (P2), f_{n+1}|P^n = f_n. Apply Proposition 5 to X = CP^∞, X_n = P^n. We get F: J CP^∞ → Q_∞, weakly multiplicative.

**Homology.** Weakly homotopic maps agree on homology, so F_*: H_*(J CP^∞;Z) → H_*(Q_∞;Z) is a ring homomorphism. The source is the tensor algebra on H̃_*(CP^∞), i.e. the free associative ring on b_n = [P^n], n ≥ 1. By (P3) the target is NSym and F_*(b_n) = f_{n*}[P^n] = R_{0^{n-1}}.

The elements R_{0^{n-1}} generate NSym. In fact R_{0^{a-1}} R_t = R_{0^a t} + R_{0^{a-1}1t}. Consider a string s = 0^{a-1}1t. By induction on the length, R_t is in the subring generated by the R_{0^{n-1}}. Then R_s = R_{0^{a-1}}R_t − R_{0^a t}, where 0^a t has the same length and one 1 fewer; so induction on the number of 1's finishes. (These R_{0^{n-1}} are the noncommutative complete functions H_n.)

So F_* is surjective. With the degree of b_n equal to n, both sides are free of rank 2^{n-1} in each degree n ≥ 1, the number of compositions of n. A surjection between free abelian groups of the same finite rank is an isomorphism. So F_* is an isomorphism.

**Conclusion.** J CP^∞ and Q_∞ are simply connected and have the homotopy type of CW complexes. By Whitehead's theorem F is a homotopy equivalence, and a pointed one since the spaces are well-pointed. So F is an isomorphism in W. It is compatible with multiplications in W. An isomorphism compatible with the multiplications is an isomorphism of group objects.

By James's theorem there is, for connected CW complexes X, a homotopy equivalence J X → ΩΣX that is an H-map (through the strictly multiplicative map to Moore loops). So J CP^∞ ≅ ΩΣCP^∞ as group objects of W. Hence Q_∞ ≅ ΩΣCP^∞ as group objects of W, and in particular the two spaces are homotopy equivalent. ∎

## 4. Checks and remaining uncertainty

* The proof relies on (P1)–(P3) as proved in arXiv:2609.30257v1. I read Section 7 and the statements it cites from Section 4 (4.3.9, 4.3.11, 4.3.12), but did not re-derive the proofs in Section 4. The conjecture presupposes these results.
* `check_nsym.py` verifies in degrees 1 to 6 that the products of the R_{0^{k-1}} form a Z-basis of NSym (determinant ±1), from the rule R_sR_t = R_{s0t} + R_{s1t} alone. The proof does not depend on it. The topological lemmas were checked by hand only.
* The groups [K,Y] need not be abelian; no step assumes that they are.
* No lim^1 question arises. Weak homotopies are tested on finite complexes, and strict compatibility is arranged one step at a time. Only a weak H-equivalence is claimed, as in the conjecture.
* Not formalized in Lean: Mathlib lacks the James construction, and Q_∞ is not available there.

**Prior art.** Our tracker lookup, and web searches by title, authors and content, found no proof of this conjecture. The one tracker entry for this paper (Open Math Agents, pull request 209708) was reported by an earlier reading in this project to concern Proposition 2.4.1; I could not open it myself. Not searched: Zenodo, the Palomar registry, Semantic Scholar (blocked), and part of GitHub search (rate limit). Extension theorems of the type of Proposition 5 for homotopy associative H-spaces are classical and go back to James; no novelty is claimed for that ingredient.

## References

1. T. Gonzales, T. Le, C. Lowen, arXiv:2609.30257v1.
2. I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197. (Cited from memory.)
3. A. Hatcher, *Algebraic Topology*, Sections 3.C and 4.J. (Cited from memory.)
4. A. Baker, B. Richter, *Quasisymmetric functions from a topological point of view*, Math. Scand. 103 (2008). (As cited in 1.)
