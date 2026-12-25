# Conjecture 54 of arXiv:2401.01135: a proof

**Source.** Z. Heng, X. Li, Y. Wu, Q. Wang, *Two families of linear codes with desirable properties from some functions over finite fields*, arXiv:2401.01135 (v2), Conjecture 54. It is stated after Examples 48 to 53 and is used in Corollary 55.

**Verdict.** We claim a proof. We prove a stronger statement: the restriction (e, εη0(-1)) ≠ (2,-1) is not needed, and neither are the RF conditions (f(0)=0 and homogeneity). The statement holds for every weight class, not only the minimum weight.

## 1. Setting (as in the paper)

- p is an odd prime, e ≥ 2, q = p^e, and Tr = Tr_{q/p}.
- ζ = ζ_p = e^{2πi/p}, p* = (-1)^{(p-1)/2} p, and η0 is the quadratic character of F_p.
- W_f(β) = Σ_{x∈F_q} ζ^{f(x) - Tr(βx)}.
- f : F_q → F_p is *weakly regular bent* if W_f(β) = ε √p*^e ζ^{f*(β)} for all β. Here ε ∈ {±1} is fixed and f* : F_q → F_p (equation (6) of the paper).
- RF (Definition 12) is the set of weakly regular bent f with f(0)=0 and f(ax) = a^h f(x) for a ∈ F_p^*, where h is even and gcd(h-1,p-1)=1.
- The code is C_f = {c_{a,b,c} = (a f(x) + Tr(bx) + c)_{x∈F_q} : a∈F_p, b∈F_q, c∈F_p} (Equation (5) and Theorem 40).
- Designs are formed as in Section 2 of the paper: B_κ is the set of supports of the weight-κ codewords, and (P, B_κ) should be a 1-(n,κ,λ) design with λ ≥ 1.

**Conjecture 54.** If f ∈ RF and (e, εη0(-1)) ≠ (2,-1), then the supports of the minimum-weight codewords of C_f form a 1-design, and so do the supports of the minimum-weight codewords of C_f^⊥.

The brief we were given states the conjecture correctly. One small note: in the excluded case, d(C_f^⊥) = 4 rather than 3, and Corollary 41 gives 2-designs there.

## 2. Theorem (stronger than the conjecture)

**Theorem.** Let f : F_q → F_p be any weakly regular bent function (p odd, e ≥ 1). For every weight w, and for C = C_f and for C = C_f^⊥, the number of weight-w codewords of C whose support contains a coordinate x0 is the same for all x0 ∈ F_q. As a result, for every w with A_w(C) > 0, the supports of the weight-w codewords of C form a 1-(q, w, λ_w) design with λ_w ≥ 1.

The conjecture is the case where w is the minimum weight of C_f or of C_f^⊥, with f ∈ RF.

### 2.0 Preliminaries

(a) *Galois action.* For y ∈ F_p^* let σ_y be the automorphism of Q(ζ) with ζ ↦ ζ^y. Then σ_y(√p*) = η0(y)√p* (Lemma 15 of the paper; this is the standard quadratic Gauss sum fact). Applying σ_y to the definition of weak regularity gives, for any weakly regular bent g with sign ε_g and dual g*:

  Σ_x ζ^{y g(x) - Tr(yβx)} = σ_y(W_g(β)) = ε_g η0(y)^e √p*^e ζ^{y g*(β)}.   (1)

(b) *The dual's Walsh transform.* We prove this directly rather than citing [24, 25]. Write W_{f*}(z) = Σ_β ζ^{f*(β) - Tr(βz)}. Substituting ζ^{f*(β)} = W_f(β)/(ε√p*^e) and using Σ_β ζ^{-Tr(β(x+z))} = q[x = -z], we get

  W_{f*}(z) = q ζ^{f(-z)} / (ε √p*^e) = ε η0(-1)^e √p*^e ζ^{f(-z)},

because q = p^e = η0(-1)^e (p*)^e = η0(-1)^e √p*^{2e}. So f* is weakly regular bent, with sign ε' = ε η0(-1)^e and dual f**(z) = f(-z).

(c) *The parametrisation is injective.* The map (a,b,c) ↦ c_{a,b,c} is F_p-linear. Its kernel is trivial: if a ≠ 0, then f = -(Tr(bx)+c)/a would be affine, so |W_f(-b/a)| = q ≠ p^{e/2}. If a = 0, then Tr(bx) + c ≡ 0 forces b = 0 and c = 0. So |C_f| = p^{e+2}, and we may count codewords by their parameters.

### 2.1 Weights of the codewords

For a ≠ 0, write c_{a,b,c} = a·(f(x) + Tr(b'x) + c') with b' = b/a and c' = c/a. This is a bijection (a,b,c) ↔ (a,b',c') on a ≠ 0. Let N be the number of zeros. Then

  N = (1/p) Σ_{y∈F_p} Σ_x ζ^{y(f(x)+Tr(b'x)+c')} = p^{e-1} + (1/p) Σ_{y≠0} ζ^{yc'} σ_y(W_f(-b')).

By (1) this equals p^{e-1} + (ε√p*^e/p) T(u), where

  u := f*(-b') + c',   T(u) := Σ_{y∈F_p^*} η0(y)^e ζ^{yu}.

So for a ≠ 0 the weight is wt = q - p^{e-1} - (ε√p*^e/p) T(u) =: w(u). It depends only on u ∈ F_p. For a = 0 the weight is q - p^{e-1} if b ≠ 0, q if b = 0 and c ≠ 0, and 0 if b = c = 0.

(Since |T(u)| ≤ p-1, every nonzero weight is at least p^{e/2-1}(p-1)(p^{e/2}-1) ≥ 2 for e ≥ 2. So puncturing C_f at one coordinate is injective.)

### 2.2 Codewords that vanish at x0

Fix x0. Let a ≠ 0 and put β = -b'. The codeword vanishes at x0 iff c' = -f(x0) + Tr(βx0). It then has u = f*(β) + Tr(βx0) - f(x0). For s ∈ F_p let

  M_{x0}(s) := #{β ∈ F_q : f*(β) + Tr(βx0) = f(x0) + s}.

The number of codewords with a ≠ 0 that have u = s and vanish at x0 is (p-1)·M_{x0}(s), because a ranges over F_p^* and c' is determined. By orthogonality, then (1) applied to g = f* with (b), and z = -x0:

  M_{x0}(s) = p^{e-1} + (1/p) Σ_{y≠0} ζ^{-y(f(x0)+s)} σ_y(W_{f*}(-x0))
        = p^{e-1} + (1/p) Σ_{y≠0} ζ^{-y(f(x0)+s)} ε' η0(y)^e √p*^e ζ^{y f(x0)}
        = p^{e-1} + (ε'√p*^e/p) T(-s).

This **does not depend on x0**. The codewords with a = 0 that vanish at x0 are those with c = -Tr(bx0), one for each b. Exactly q-1 of them have weight q-p^{e-1} (b ≠ 0), one is the zero word, and none has weight q.

For a weight w, let S_w = {u : w(u) = w}. The number of weight-w codewords vanishing at x0 is

  Z_w = (p-1) Σ_{s∈S_w} M_{x0}(s) + (q-1)[w = q-p^{e-1}],

and this is independent of x0. The total A_w(C_f) is also independent of x0, so the number of weight-w codewords whose support contains x0, namely A_w - Z_w, is constant. **This proves the claim for C_f.**

### 2.3 The dual code

Let C' be C_f punctured at x0. Its weight distribution is

  A'_j = #{c ∈ C_f: wt c = j, c(x0)=0} + #{c ∈ C_f: wt c = j+1, c(x0) ≠ 0},

which by 2.2 is independent of x0. Puncturing is injective by 2.1, so |C'| = p^{e+2}. Now (C')^⊥ is the code C_f^⊥ shortened at x0. Indeed, v ∈ F_p^{q-1} is orthogonal to C' iff v with a 0 inserted at x0 is orthogonal to C_f. Shortening preserves weights. So the number of weight-w codewords of C_f^⊥ with v(x0) = 0 equals A_w((C')^⊥). By the MacWilliams identity this is determined by (A'_j)_j, so it is independent of x0. Subtracting from A_w(C_f^⊥) shows that the number of weight-w dual codewords whose support contains x0 is constant. **This proves the claim for C_f^⊥.**

### 2.4 From codeword counts to designs

Let c, c' be codewords of minimum weight d in a linear code with the same support. Pick i in that support. Then c - (c_i/c'_i)c' has weight < d, so it is 0, and c and c' are proportional. So each block (support) of minimum weight comes from exactly p-1 codewords. The number of blocks through x0 is therefore (constant)/(p-1), which is constant. (For other weights, supports can coincide for non-proportional words. Counted as a multiset of blocks the result still holds. We do not need it for the conjecture.)

λ ≥ 1 follows from double counting: λ·q = |B|·d > 0. For C_f^⊥ this needs C_f^⊥ ≠ 0, which holds because e+2 < q.

## 3. Numerical verification

`verify.py` (in this folder) builds C_f explicitly. It checks weak regularity through the Walsh spectrum, then checks two things for every weight class:
- the number of codewords of C_f through each point is the same;
- the number of weight-3 dual codewords through each point is the same. These are counted directly as 3-subsets of collinear points of the graph {(x,f(x))} ⊂ F_p^{e+1}.

Cases checked:
- p=3, e=2,3,4,5; p=5, e=2,3; p=7, e=2.
- f = Tr(x^2) and Tr(ωx^2).
- Coulter–Matthews functions Tr(x^{(3^k+1)/2}) with gcd(k,e)=1.
- The non-quadratic function of Example 53.
- Non-homogeneous shifts f(x+t)+Tr(sx)+c, which are outside RF.

Every case passes ("ALL OK"). The design parameters agree with Examples 48 to 53 of the paper. For example, at (3,3) we get 30 minimum-weight codewords through each point, i.e. 15 blocks, matching 1-(27,15,15), and λ⊥ = 4. At (3,5) we get λ⊥ = 40, at (5,3) λ⊥ = 36, at (7,2) λ⊥ = 30, and at (3,4) for Example 53, 204/2 = 102 blocks and λ⊥ = 10. In the excluded case (e=2, εη0(-1) = -1) there are no weight-3 dual words, as Theorem 40 predicts.

## 4. Lean formalisation (accepted)

`solution.lean` in this folder was accepted by the checker (id `own_arXiv_2401_01135_Conjecture_54_84741f06`; axioms: propext, Classical.choice, Quot.sound). The statement `Swarm.Statement` is the draft statement: p an odd prime, e >= 2, f in RF with Walsh sign ε and dual f*, (e, εη0(-1)) ≠ (2,-1), and the conclusion that the supports of the minimum-weight words of C_f, and those of C_f^⊥, form a 1-design with λ >= 1 (blocks counted as a set of supports). The proof does not use the RF conditions or the exclusion.

The formal proof takes a slightly different route from Sections 2.0-2.3. It needs neither the Galois action σ_y nor the explicit weight formulas.

- **Value distributions from one character sum.** If g1, g2 : A → F_p satisfy Σ ζ^{g1} = Σ ζ^{g2}, then #{g1 = s} = #{g2 = s} for every s. Proof: the integers c_s = #{g1=s} - #{g2=s} satisfy Σ c_s ζ^s = 0. The cyclotomic polynomial Φ_p = 1+X+...+X^{p-1} is the minimal polynomial of ζ over Q, so it divides Σ c_s X^s, which has degree <= p-1. Hence all c_s are equal, and Σ c_s = 0 makes them 0. This replaces fact (1).
- **C_f.** We count parameters (a,b,c) instead of codewords. The parametrisation is linear, so every codeword has the same number of preimages, and we do not need to prove injectivity. Fix x0 and t. The condition c_{a,b,c}(x0) = t fixes c. For a = 0, a translation x -> x - x0 removes x0. For a ≠ 0, put β = -b/a. By the lemma, the weight of the codeword is a function of f*(β) + c/a = h_{x0}(β) + t/a, where h_{x0}(β) = f*(β) + Tr(βx0) - f(x0). The Walsh identity together with Σ_β ζ^{Tr(βy)} = q[y=0] gives K · Σ_β ζ^{h_{x0}(β)} = q, where K = ε√p*^e. This does not depend on x0, so by the lemma the distribution of h_{x0} does not depend on x0 either. Result: for all t and k, #{v in C_f : v(x0) = t, wt v = k} does not depend on x0. This replaces 2.1-2.2 and step (b).
- **C_f^⊥.** This replaces the puncturing/MacWilliams step 2.3. Using 1_{v ⊥ C} = |C|^{-1} Σ_{c∈C} ζ^{<v,c>}, we get |C| · Σ_{v ⊥ C, v(x0)=1} X^{wt v} = Σ_{c∈C} X ζ^{c(x0)} E(0)^{z} E(1)^{n}. Here E(r) = Σ_s X^{[s≠0]} ζ^{sr}, and z and n are the numbers of zero and nonzero coordinates of c outside x0. Each term depends only on (c(x0), wt c), so the previous point shows that the polynomial does not depend on x0. Comparing coefficients gives the claim.
- **Designs.** Let d be the minimum weight. Mapping a word to its support is a bijection from {v : wt v = d, v(x0) = 1} onto the blocks through x0. It is injective because the difference of two such words with the same support has smaller weight. So the block counts do not depend on x0, and λ >= 1 because a nonzero word exists. For C_f this word is the constant 1. For C_f^⊥ it comes from rank-nullity, since e+2 < p^e.

## 5. Remaining doubts

- None for the formal statement as written, beyond checking that it matches the paper. The formal statement counts blocks as a set of supports, following Section 2 of the paper ("B_κ the set of supports").

## References

- Z. Heng, X. Li, Y. Wu, Q. Wang, arXiv:2401.01135v2.
- W. C. Huffman, V. Pless, Fundamentals of Error-Correcting Codes, CUP 2003.
- T. Helleseth, A. Kholosha, Monomial and quadratic bent functions over finite fields of odd characteristic, IEEE Trans. IT 52 (2006) (duals of weakly regular bent functions).
