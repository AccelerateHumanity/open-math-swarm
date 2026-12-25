# Q_∞ ≅ ΩΣCP^∞ as weak H-groups (proof of Conjecture 7.2.5 of arXiv:2609.30257)

**Source.** T. Gonzales, T. Le, C. Lowen, *A quasisymmetric analog of Grassmannian Schubert varieties*, arXiv:2609.30257v1, Conjecture 7.2.5.

**Statement.** "Q_∞ is isomorphic to ΩΣCP^∞ as a group object in the weak homotopy category. In particular, Q_∞ and ΩΣCP^∞ are homotopy equivalent as topological spaces."

**Verdict.** True; complete proof below, relying on results of the paper listed in §0. Not refereed, not formalized. The topological ingredient (Theorem 5) is a weak-homotopy version of James's classical extension theorem for homotopy associative H-spaces; a self-contained proof is given because the paper's product is only defined up to *weak* homotopy. The authors propose this strategy after the conjecture, and leave the gluing open.

## 0. Setting

*Weak homotopy category* W (Def. 7.1.6): objects are well-pointed spaces of the homotopy type of a CW complex; morphisms are pointed maps, where f₁, f₂: X → Y are identified if f₁g ≃ f₂g (pointed) for every pointed g: Z → X with Z a finite CW complex. A weak H-group is a group object of W.

Complexes are pointed at a vertex, Σ is reduced suspension, [K,Y] is the set of pointed homotopy classes, and 1 is the class of the constant map. For K a finite complex, Hom_W(K,Y) = [K,Y] (test with g = id_K). Hence, if Y is a weak H-group, **[K,Y] is a group, natural in the finite complex K**, with unit 1. It need not be abelian.

Used from the paper, with Y = Q_∞ and X_s the variety of a snake den s:

* (P1) Q_∞ is a simply connected weak H-group (§7.1, Prop. 7.1.11).
* (P2) All slither embeddings X_s → Q_∞ of one den are homotopic; a slither morphism X_s → X_{s'} followed by a slither embedding of X_{s'} is a slither embedding of X_s (§7.1, from Cor. 4.3.9).
* (P3) H_*(Q_∞;Z) = NSym as rings, and for a snake s a slither embedding sends [X_s] to the ribbon function R_s (Thms 4.3.12, 7.2.1).

From now on Y is a weak H-group.

## 1. Smash quotients inject

**Lemma 1.** Let A_1,…,A_k (k ≥ 1) and W be finite complexes. The quotient map (A_1×…×A_k)∧W → A_1∧…∧A_k∧W induces an injective homomorphism on [–,Y].

*Proof.* k = 1 is trivial. For k = 2 use the cofibration (A∨B)∧W → (A×B)∧W with quotient A∧B∧W, and its Puppe sequence

[Σ(A×B)∧W, Y] –ρ→ [Σ(A∨B)∧W, Y] → [A∧B∧W, Y] → [(A×B)∧W, Y].

The second group is [ΣA∧W,Y] × [ΣB∧W,Y]. ρ is onto: (a,b) is the restriction of pr_A^*a · pr_B^*b, because pr_B is constant on A and pr_A is constant on B. By exactness the last map has trivial kernel. It is a homomorphism of groups, so it is injective. For k > 2 factor the quotient map as

(A_1×(A_2×…×A_k))∧W → A_1∧(A_2×…×A_k)∧W → A_1∧(A_2∧…∧A_k)∧W,

and use k = 2 with the same W, then k−1 with W replaced by A_1∧W. ∎

Taking W = S⁰: [A_1∧…∧A_k,Y] → [A_1×…×A_k,Y] is injective.

**Lemma 2 (detection).** Let L be a finite complex with subcomplexes * = L_0 ⊂ L_1 ⊂ … ⊂ L_r = L. For each a = 1,…,r let P_a be a finite product of finite complexes and φ_a: P_a → L_a a pointed map such that P_a → L_a → L_a/L_{a−1} is, up to a homeomorphism of the target, the quotient map from the product P_a to the corresponding smash product. If u, v ∈ [L,Y] satisfy φ_a^*u = φ_a^*v for all a, then u = v.

*Proof.* Let w = uv^{-1}; then φ_a^*w = 1 for all a. We show w|L_a = 1 by induction on a. If w|L_{a−1} = 1, then by homotopy extension w|L_a is the pullback of some z ∈ [L_a/L_{a−1},Y]. The pullback of z to P_a is φ_a^*w = 1, so z = 1 by Lemma 1, and w|L_a = 1. ∎

## 2. The two cases needed

X is a finite complex. J_mX is the space of words of length ≤ m in X with * as identity; q_m: X^m → J_mX is the quotient map; FW_m ⊂ X^m is the fat wedge (some coordinate is *). J_mX is the pushout of X^m ⊃ FW_m → J_{m−1}X, a finite complex with J_{m−1}X as a subcomplex and J_mX/J_{m−1}X = X^m/FW_m = X^{∧m}. For S ⊂ {1,…,m} let X^S ⊂ X^m be the set of points whose coordinates outside S are *.

**Lemma 3.** (a) An element of [FW_m,Y] is determined by its restrictions to the X^S with S a proper subset of {1,…,m}.
(b) (q_m×q_k)^*: [J_mX×J_kX,Y] → [X^m×X^k,Y] is injective. In particular (k = 0) q_m^* is injective.

*Proof.* (a) List the nonempty proper subsets S_1, S_2, … with nondecreasing size, and let L_a = X^{S_1}∪…∪X^{S_a}. Since X^S∩X^T = X^{S∩T}, and all proper subsets of S_a occur before S_a, X^{S_a}∩L_{a−1} is the fat wedge of X^{S_a}. So L_a/L_{a−1} = X^{∧S_a}, and Lemma 2 applies to the inclusions φ_a: X^{S_a} → L_a.

(b) List the pairs (i,j) ≠ (0,0), 0 ≤ i ≤ m, 0 ≤ j ≤ k, with nondecreasing i+j; let L_a be the union of the first a sets J_iX×J_jX. The last one, J_i×J_j, meets J_{i'}×J_{j'} in J_{min(i,i')}×J_{min(j,j')}, so it meets L_{a−1} in J_{i−1}×J_j ∪ J_i×J_{j−1} (with J_{−1} = ∅; if i or j is 0 the corresponding term is absent, and the intersection still contains the basepoint). Hence L_a/L_{a−1} = X^{∧i}∧X^{∧j}, with X^{∧0} = S⁰, and φ_a = q_i×q_j: X^i×X^j → J_i×J_j induces the smash quotient. Now let u, v have the same image under (q_m×q_k)^*. The composite X^i×X^j ⊂ X^m×X^k → J_m×J_k is q_i×q_j followed by the inclusion, so φ_a^*u = φ_a^*v for all a, and u = v by Lemma 2. ∎

## 3. Extension over the James construction

For f ∈ [X,Y] put f_m = pr_1^*f · pr_2^*f ⋯ pr_m^*f ∈ [X^m,Y] (f_0 = 1). Since pr_i is constant on X^S for i ∉ S, the restriction of f_m to X^S ≅ X^{|S|} (order-preserving identification) is f_{|S|}.

**Lemma 4.** Let X be a finite complex, f ∈ [X,Y]. For each m there is a unique F_m(f) ∈ [J_mX,Y] with q_m^*F_m(f) = f_m. Moreover F_1(f) = f and

1. F_m(f)|J_iX = F_i(f) for i ≤ m;
2. F_m(f)|J_mX' = F_m(f|X') for a subcomplex X' ⊂ X;
3. c^*F_{m+k}(f) = pr_1^*F_m(f) · pr_2^*F_k(f), where c: J_mX×J_kX → J_{m+k}X is concatenation.

*Proof.* Uniqueness is Lemma 3(b). (1), (2), (3) follow from injectivity of q_i^*, q_m^* and (q_m×q_k)^*: after pullback both sides are f_i, (f|X')_m, and f_{m+k} respectively. For (3) use c∘(q_m×q_k) = q_{m+k} and associativity in the group [X^m×X^k,Y].

Existence by induction on m; m = 0, 1 are clear. Let φ: J_{m−1}X → Y represent F_{m−1}(f), let g: X^m → Y represent f_m, and let d = q_m|FW_m: FW_m → J_{m−1}X. For S a proper subset, d|X^S is q_{|S|} followed by the inclusion J_{|S|}X ⊂ J_{m−1}X, so φd|X^S has class q_{|S|}^*F_{|S|}(f) = f_{|S|} by (1). This is also the class of g|X^S. By Lemma 3(a), φd ≃ g|FW_m. By homotopy extension we may change g in its homotopy class so that g|FW_m = φd strictly. Then g and φ glue to a map J_mX → Y whose class pulls back to f_m. ∎

**Theorem 5.** Let X be a CW complex that is the union of finite subcomplexes X_1 ⊂ X_2 ⊂ …, let Y be a weak H-group with product μ, and let f: X → Y be a pointed map. There is a pointed map F: JX → Y with F|X = f up to weak homotopy, such that F∘c and μ∘(F×F): JX×JX → Y are weakly homotopic, c being the product of JX.

*Proof.* The finite subcomplexes K_n = J_nX_n exhaust JX. Let F^{(n)} = F_n(f|X_n) ∈ [K_n,Y]. By Lemma 4(1),(2), F^{(n+1)}|K_n = F^{(n)}. Choosing representatives one after the other, and using homotopy extension for K_n ⊂ K_{n+1}, we make these equalities strict; the union is a map F. On X_n = J_1X_n it has class f|X_n. Also F|J_{2n}X_n = F_{2n}(f|X_n), as J_{2n}X_n ⊂ K_{2n}.

Let g: Z → JX×JX be pointed, Z a finite complex. Its image is compact, so lies in some K_n×K_n. On K_n×K_n, F∘c has class c^*F_{2n}(f|X_n), which by Lemma 4(3) is pr_1^*F^{(n)} · pr_2^*F^{(n)}, the class of μ∘(F×F). So F∘c∘g ≃ μ∘(F×F)∘g. ∎

(For X countable, JX×JX with the product topology is a CW complex and c is continuous; this covers X = CP^∞.)

## 4. Proof of the conjecture

**The map f: CP^∞ → Q_∞.** By §3.3 of the paper the snake with binary string 0^{n−1} (word x0^{n−1}y) comes from U_{1,2} by n−1 parallel extensions, so it is U_{1,n+1}. Its base polytope is the standard n-simplex, and its variety is P^n. The word x0^{n−1}yℓ (add a loop) is a slither x0^{n−1}y → x0^n y; it identifies the simplex with the facet x_{n+2} = 0 of the next one, so the induced map is a coordinate embedding P^n ⊂ P^{n+1}. Let e_n: P^n → Q_∞ be a slither embedding. By (P2), e_{n+1}|P^n ≃ e_n. By homotopy extension, choose successively maps homotopic to the e_n that agree strictly; their union is a map f: CP^∞ → Q_∞, which may be taken pointed since Q_∞ is path-connected. So f|P^n ≃ e_n for all n.

**The map F.** Q_∞ is a weak H-group by (P1). Theorem 5 gives F: J CP^∞ → Q_∞, multiplicative up to weak homotopy, extending f.

**Homology.** Weakly homotopic maps induce the same map on homology, since every homology class is carried by a finite complex. So F_*: H_*(J CP^∞;Z) → H_*(Q_∞;Z) = NSym is a ring homomorphism. Its image contains f_*[P^n] = R_{0^{n−1}} for n ≥ 1, by (P3). With the paper's convention (0 = next box to the right) R_{0^{n−1}} is the single-row function, the complete function H_n. The H_n generate NSym: from R_sR_t = R_{s0t} + R_{s1t}, the product R_{0^{a_1−1}}⋯R_{0^{a_k−1}} is the sum of the R_u over all u obtained from s = 0^{a_1−1}10^{a_2−1}1⋯10^{a_k−1} by changing some of the 1's to 0's. So these products are unitriangular with respect to the basis R_s. Hence F_* is onto.

J CP^∞ has one cell for each finite sequence (n_1,…,n_k) of positive integers, of real dimension 2(n_1+…+n_k). So H_{2d}(J CP^∞) is free of rank 2^{d−1} (d ≥ 1), as is NSym in degree d, and odd homology vanishes. A surjection between free abelian groups of the same finite rank is an isomorphism, so F_* is an isomorphism.

**Conclusion.** J CP^∞ is simply connected (one 0-cell, no 1-cells), and Q_∞ is simply connected by (P1). Both have the homotopy type of CW complexes. By Whitehead's theorem F is a homotopy equivalence, and a pointed one because the spaces are well-pointed. So F is an isomorphism in W commuting with the products, i.e. an isomorphism of group objects of W (units and inverses are then respected automatically).

James's theorem: for a connected countable CW complex X, the map JX → Ω'ΣX to Moore loops, sending x to the loop t ↦ (x,t) with length rescaled to a function vanishing only at *, and extended multiplicatively, is a strict homomorphism of monoids and a weak homotopy equivalence. By Milnor ΩΣX has the homotopy type of a CW complex, so this is a homotopy equivalence; and Ω'ΣX ≃ ΩΣX respects products up to homotopy. ΩΣX is well-pointed because ΣX is. So J CP^∞ ≅ ΩΣCP^∞ as group objects of W.

Therefore Q_∞ ≅ ΩΣCP^∞ as group objects of W, and the two spaces are homotopy equivalent. ∎

## 5. Checks and what remains uncertain

* The proof depends on (P1)–(P3) as proved in the paper. I read Section 7, the conventions in §§2.4, 3.1–3.3 and the statements and proofs of 4.3.11 and 4.3.12; I did not re-derive the combinatorial proof of Lemma 4.3.7, on which Corollary 4.3.9 rests. The conjecture itself presupposes these results, since they are used to define the product on Q_∞.
* Commutativity of [K,Y] is never used. No lim¹ problem arises: only weak homotopies are claimed, and strict compatibility is arranged one step at a time.
* `check_generators.py` confirms for degrees 1 to 9, from R_sR_t = R_{s0t}+R_{s1t} alone, that the products of the R_{0^{a−1}} form a Z-basis (determinants ±1). The topological lemmas have been checked by hand only.
* Another agent of this project (folder ending in routeC) wrote up a proof independently and at the same time. The overall route is the same; its gluing lemma is proved differently, by coordinate retractions and correction terms instead of Lemmas 1 and 2. I read it after finding the argument above, and found no error in it.
* No Lean formalization: Mathlib has neither the James construction nor these toric varieties. No Lean draft was written.

**Prior art.** GitHub search by paper number and content, and web searches by title, authors and content, found no earlier proof. The Open Math Agents entry for this paper (read in a clone of its main branch) formalizes only Proposition 2.4.1. The extension theorem for homotopy associative H-spaces is classical (James); search extracts also attribute versions with uniqueness to later papers, e.g. arXiv:math/9803055, seen as an extract only. Zenodo, the Palomar registry and Semantic Scholar were blocked and not searched.

## References

1. T. Gonzales, T. Le, C. Lowen, arXiv:2609.30257v1.
2. I. M. James, *Reduced product spaces*, Ann. of Math. 62 (1955), 170–197 (from memory).
3. A. Hatcher, *Algebraic Topology*, §3.C, §4.J (from memory).
4. J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. AMS 90 (1959) (from memory).
5. A. Baker, B. Richter, *Quasisymmetric functions from a topological point of view*, Math. Scand. 103 (2008) (as cited in 1).
