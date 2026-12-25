# Palindromic Bruhat preclosure of Phi_u ∪ Phi_w is 2-closed (Lim, Conjecture 4.3)

**Source.** M. Y. Lim, *On inversion sets of joins in weak Bruhat order*, arXiv:2609.25395v1, Conjecture 4.3
(stated there "for an arbitrary finite Coxeter group W").

**Statement.** Let (W,S) be a finite Coxeter system, Φ⁺ its positive roots, l the length, Φ_w = Φ⁺ ∩ w(Φ⁻).
For A ⊆ Φ⁺ let cl(A) be the 2-closure, and let pbr(A) be the set of β ∈ Φ⁺ with s_β = t_1 t_2 … t_m, all t_r reflections
of roots in A, l(t_1…t_r) < l(t_1…t_{r+1}) for 0 ≤ r < m, and t_r = t_{m+1−r}. Then pbr(Φ_u ∪ Φ_w) is 2-closed for all u, w ∈ W.

**Verdict.** Proved, and in fact pbr(Φ_u ∪ Φ_w) = cl(Φ_u ∪ Φ_w) = Φ_{u∨w}.
The proof uses the classification: a proof by hand for A, B, D, E, I_2(m), and a finite computation in exact integer
arithmetic for H3, H4, F4. It is not type-uniform (Lim hoped the conjecture would lead to a uniform proof of Dyer's conjecture).
It is not formalized in Lean. Types A, D, E are Lim's Theorem 1.5; a proof is included for completeness.

## 0. Preliminaries

Notation: s_α reflection, Φ_α := Φ_{s_α} = {γ ∈ Φ⁺ : s_α γ ∈ Φ⁻}. Since s_αγ = γ − ⟨γ,α^∨⟩α, γ ∈ Φ_α implies (γ,α) > 0.
Nothing depends on the lengths of the roots: rescaling roots by positive factors changes neither 2-closedness nor pbr.
So for B_n we may use the crystallographic root system.

**(0.1)** [Lim, Lemma 3.6] For α_1,…,α_l ∈ Φ⁺, t_r = s_{α_r}, the word t_1…t_{l−1} t_l t_{l−1}…t_1 = s_β has increasing prefixes
iff t_1…t_r(α_{r+1}) ∈ Φ_β for 0 ≤ r ≤ l−1. (l(x s_α) > l(x) iff x(α) > 0; the second half of the word gives the
condition s_β t_1…t_r(α_{r+1}) < 0.) If this holds, t_1…t_{l−1}(α_l) is positive and equals β.

**(0.2)** [Lim, Theorem 1.4] A ⊆ pbr(A) ⊆ cl(A). *Proof of the second inclusion.* In (0.1) put β_r = t_r…t_1(β), so β_{l−1} = α_l.
Since t_1…t_r(α_{r+1}) ∈ Φ_β, its product with β is positive, i.e. (β_r, α_{r+1}) > 0, so β_r = β_{r+1} + cα_{r+1} with c > 0.
Going down from r = l−1 to 0, β_r is positive and in cl(A). ∎

**(0.3)** Complements. Φ⁺ \ Φ_w = Φ⁺ ∩ w(Φ⁺) is 2-closed, so the complement of C = Φ_u ∪ Φ_w is 2-closed ("C is 2-coclosed").
So if λ ∈ C is a nonnegative combination of two positive roots, one of the two is in C.

**(0.4)** Reduction to irreducible W. If W = W_1 × W_2, then Φ = Φ_1 ⊔ Φ_2 is an orthogonal union, no root is a combination of
a root of Φ_1 and one of Φ_2 with both coefficients nonzero, and lengths restrict. So C, coclosedness, cl and pbr split:
cl(C) = cl(C∩Φ_1) ∪ cl(C∩Φ_2) and pbr(C) ⊇ pbr(C∩Φ_1) ∪ pbr(C∩Φ_2). It suffices to prove cl(C) ⊆ pbr(C) in each factor, since then
pbr(C) = cl(C) is 2-closed.

**Lemma 1.** Let C ⊆ Φ⁺, α ∈ C, β' ∈ pbr(C), (α,β') < 0 and Φ_α ∩ Φ_{β'} = ∅. Then β = s_α(β') is in pbr(C).

*Proof.* β = β' + k'α with k' > 0 is positive. Let t_1…t_l…t_1 be a palindrome for s_{β'} as in (0.1), γ_r = t_1…t_r(α_{r+1}) ∈ Φ_{β'}.
Then s_β = s_α s_{β'} s_α is the palindrome s_α t_1 … t_l … t_1 s_α. By (0.1) we need α ∈ Φ_β and s_α(γ_r) ∈ Φ_β.

* s_α γ_r > 0 because γ_r ∈ Φ_{β'} is not in Φ_α. Also s_β s_α γ_r = s_α s_{β'} γ_r = −s_α(γ') with γ' = −s_{β'}γ_r ∈ Φ_{β'}, so
  γ' ∉ Φ_α, s_αγ' > 0 and s_β s_αγ_r < 0.
* s_{β'}α = α + kβ' with k > 0, and kk' = 4(α,β')²/((α,α)(β',β')).
  Now −s_β α = s_α s_{β'} α = −α + k(β' + k'α) = kβ' + (kk' − 1)α. This is a root with a positive coefficient k at β'.
  In the cases used below the root system is crystallographic, so kk' is a positive integer, kk' ≥ 1, and the root is positive. So α ∈ Φ_β. ∎

(So Lemma 1 is claimed only for crystallographic Φ, which is all we use: types A, D, E, B.)

**Lemma 2.** Let all roots of Φ have norm (γ,γ) = 2 and Φ be crystallographic, and α, β' ∈ Φ⁺, (α,β') = −1. Then Φ_α ∩ Φ_{β'} = ∅.

*Proof.* Let γ be in both. Then (γ,α), (γ,β') ≥ 1, so (γ, α+β') ≥ 2, where α+β' is a root of norm 2; so γ = α+β'. But s_α(α+β') = β' > 0. ∎

## 1. Types A, D, E (Lim, Theorem 1.5): pbr(A) = cl(A) for every A ⊆ Φ⁺

Let S be the smallest set containing A such that α ∈ A, β' ∈ S, (α,β') = −1 imply α+β' ∈ S. By Lemmas 1 and 2, S ⊆ pbr(A).
2-closedness here means closed under sums of pairs with product −1. We show β, β' ∈ S, (β,β') = −1 imply β+β' ∈ S, by induction
on the height of β. If β ∈ A this is the definition. Otherwise β = α + β_2 with α ∈ A, β_2 ∈ S, (β,α) = 1. As (β,β') = −1, β' ≠ ±α, so (β',α) ∈ {−1,0,1}.
If it is 1, then (β+β',α) = 2 and β+β' = α ∈ A. If it is 0, then (β_2,β') = −1, so β_2+β' ∈ S by induction, (α, β_2+β') = −1, and β+β' ∈ S.
If it is −1, then α+β' ∈ S, (β_2, α+β') = −1 + (β_2,β') = −1 + 0 = −1 (as (β_2,β') = (β,β') − (α,β') = 0), so β+β' = β_2 + (α+β') ∈ S by induction.
So S is 2-closed and cl(A) ⊆ S ⊆ pbr(A) ⊆ cl(A). ∎

## 2. Type I_2(m): pbr(C) = cl(C) for every 2-coclosed C

Order Φ⁺ = {ρ_1,…,ρ_m} by angle; ρ_1, ρ_m are the simple roots; ρ_j ∈ cone(ρ_i,ρ_k) for i<j<k.

* If ρ_1, ρ_m ∈ C: every reflection is an alternating word of odd length ≤ m in the two simple reflections. It is reduced and a palindrome,
  so pbr(C) = Φ⁺.
* If, say, ρ_m ∉ C: for ρ_k ∈ C and j < k, ρ_k ∈ cone(ρ_j,ρ_m), so ρ_j ∈ C. So C = {ρ_1,…,ρ_k} is 2-closed (or empty). ∎

## 3. Type B_n: pbr(C) = cl(C) for every 2-coclosed C

Positive roots: e_a (1 ≤ a ≤ n) and e_b − e_a, e_b + e_a for a < b (simple roots e_1, e_2−e_1, …, e_n−e_{n−1}).

**Lemma 3.** Φ_α ∩ Φ_{β'} = ∅ if (i) α, β' are long and (α,β') = −1, or (ii) {α,β'} = {e_a, e_b−e_a} with a < b.

*Proof.* (i) A long common γ is excluded as in Lemma 2 (the long roots form a simply-laced system and the positive long roots a positive system in it).
One of α, β' is a difference e_y − e_x, because two roots of the form e_x+e_y have product ≥ 0; its reflection permutes the e_c, so there is no short common γ.
(ii) If γ > 0 and s_{e_a}γ < 0 then γ = e_a or γ = e_a ± e_c with c < a. For these (γ, e_b − e_a) = −1 < 0, so γ ∉ Φ_{e_b−e_a}. ∎

So by Lemma 1, for α ∈ C and β' ∈ pbr(C):

* (R1) α, β' long, (α,β') = −1 ⟹ α+β' ∈ pbr(C);
* (R2) α = e_b−e_a, β' = e_a ⟹ e_b ∈ pbr(C);
* (R3) α = e_a, β' = e_b−e_a ⟹ e_b + e_a ∈ pbr(C).

Put σ = {a : e_a ∈ C}, Π = {{c,d} : c ≠ d, e_c+e_d ∈ C}. Write a → b if a < b and e_b−e_a ∈ C, and let ⇝ be the reflexive transitive closure of →.
So a ⇝ b implies a ≤ b. Let S consist of

* (S1) e_b − e_a for a ≠ b, a ⇝ b;
* (S2) e_b if c ⇝ b for some c ∈ σ;
* (S3) e_a + e_b (a ≠ b) if (S3') there are c ≠ d with {c,d} ∈ Π, c ⇝ a, d ⇝ b, or (S3'') there is c ∈ σ with c ⇝ a and c ⇝ b.

Clearly C ⊆ S.

**Step 1: S ⊆ pbr(C).** (S1): add the steps of the chain one at a time with (R1). (S2): start with e_c ∈ C and use (R2) along the chain.
(S3): one *move* replaces e_x+e_y ∈ pbr(C) by e_{x'}+e_y ∈ pbr(C), where x → x', x' ≠ y; this is (R1) with α = e_{x'}−e_x, product −1.

*Claim: if c ≠ d, a ≠ b, c ⇝ a, d ⇝ b and e_c+e_d ∈ pbr(C), then e_a+e_b ∈ pbr(C).* By symmetry let c < d. Fix chains c ⇝ a, d ⇝ b.
If b is not on the chain c ⇝ a: move d up to b (all indices met are ≥ d > c), then c up to a (never meeting b).
If b is on it, then c ⇝ b ⇝ a and b < a. Move d up to b and on to a (all indices ≥ d > c), then c up to b (all indices ≤ b < a). No collision occurs.

(S3') is the claim. (S3''): since a ≠ b, one of them, say b, is ≠ c. By (S1) e_b−e_c ∈ pbr(C), and e_c ∈ C, so e_b+e_c ∈ pbr(C) by (R3).
Now apply the claim to {c,b} with c ⇝ a, b ⇝ b.

**Step 2: S is 2-closed.** The rank 2 subsystems with a root strictly inside a cone of two positive roots are of type A_2 and B_2.
In B_2 on indices a < b the positive roots are, in angular order, e_b−e_a, e_b, e_b+e_a, e_a. The triples to check are:

1. e_b−e_a, e_c−e_b ∈ S ⟹ e_c−e_a ∈ S: ⇝ is transitive.
2. e_b−e_a, e_a+e_c ∈ S, a, b, c distinct ⟹ e_b+e_c ∈ S: prolong the chain ending in a by a ⇝ b, in both cases of (S3).
   (These are all A_2 cases: two roots e_x+e_y never have product −1.)
3. e_b−e_a, e_a ∈ S ⟹ e_b, e_b+e_a ∈ S: c ∈ σ, c ⇝ a ⇝ b gives (S2) for b and (S3'') for {a,b}.
4. e_b−e_a, e_b+e_a ∈ S ⟹ e_b ∈ S: in case (S3'') c ⇝ b, done. In case (S3') {c,d} ∈ Π with c ⇝ a, d ⇝ b. The root e_c+e_d ∈ C is the sum of
   the positive roots e_c and e_d, so by (0.3) c ∈ σ or d ∈ σ. Then c ⇝ a ⇝ b or d ⇝ b gives e_b ∈ S.
5. e_a, e_b ∈ S ⟹ e_a+e_b ∈ S: let c, d ∈ σ, c ⇝ a, d ⇝ b. If c = d this is (S3''). If c < d: 2e_d = (e_d−e_c) + (e_d+e_c) and e_d ∈ C, so by (0.3)
   e_d−e_c ∈ C, whence c ⇝ d ⇝ b and (S3'') holds with c; or {c,d} ∈ Π and (S3') holds. If d < c, exchange the roles of (a,c) and (b,d).

The remaining pairs of B_2 (neighbours in the angular order) have no root strictly between them. So S is 2-closed, and cl(C) ⊆ S ⊆ pbr(C) ⊆ cl(C). ∎

## 4. Types H3, H4, F4

For w ∈ W let J(w) be the set of α ∈ Φ_w such that {h ≤_R w : α ∉ Φ_h} has a greatest element in the right weak order (h ≤_R w iff Φ_h ⊆ Φ_w).

**Lemma 4** (Gao–Peng–Xu, arXiv:2609.27253v2, Lemma 3.3 and Remark 3.4). If w = u ∨ v, then J(w) ⊆ Φ_u ∪ Φ_v.
*Proof.* Let α ∈ J(w) with greatest element z. If α ∉ Φ_u ∪ Φ_v, then u, v ≤_R z, so w ≤_R z and α ∈ Φ_w ⊆ Φ_z, a contradiction. ∎

**Computation.** For every w in H3, F4 and H4: Φ_w ⊆ pbr(J(w)).

Hence for C = Φ_u ∪ Φ_v and w = u ∨ v: Φ_w ⊆ pbr(J(w)) ⊆ pbr(C) ⊆ cl(C) ⊆ Φ_w (Φ_w is 2-closed), so pbr(C) = cl(C) is 2-closed. ∎

`exact.cpp` does this with integers only: the roots are vectors over Z[φ], φ² = φ+1, with exact signs, and the group is a permutation group on the signed roots.
The set J(w) is found by recursion on length: for α ∈ Φ_w, {h ≤_R w : α ∉ Φ_h} is the union of the same sets for ws, s a right descent of w,
so if all of these have greatest elements and one of them is ≥_R the others, it is the greatest element for w. (If the program missed an element of J(w), the check would only be harder.)
For each w and β ∈ Φ_w \ J(w) it finds a palindrome by breadth-first search with (0.1), and then verifies the word from the definition: letters in J(w), strictly increasing lengths, product s_β.

    g++ -O2 -o exact exact.cpp && ./exact H 3 && ./exact F 4 && ./exact H 4

    type   |Φ⁺|   |W|     pairs (w, β ∈ Φ_w)   β ∈ J(w)   longest palindrome used   failures
    H3      15     120          900              604              13                    0
    F4      24    1152        13824             7590              15                    0
    H4      60   14400       432000           162244              45                    0

(runtime under a second; A4, B4, D4 also give no failure). The Lim criterion and J(w) were checked independently by `checkJ.py`, which computes J(w)
from its definition by brute force and does not use the recursion: all w in B3 and H3, 40 random w in F4, no failure.
An earlier, separate floating-point computation tested all pairs (u,w) in H3, F4, H4 directly and also found no failure.

By (0.4) and the classification of finite irreducible Coxeter groups (A, B, D, E6–E8, F4, H3, H4, I_2(m)), the conjecture follows. ∎

## 5. Checks of the type B argument

`typeB.py` (exact rational arithmetic) runs over all 2-coclosed C in B2 (11 sets) and B3 (139 sets) and 314 random ones in B4: in every case
S = cl(C) = pbr(C), with S given by (S1)–(S3).

## 6. Remarks and what remains open

* For A, D, E (any C) and B_n, I_2(m) (any 2-coclosed C) more is proved than the conjecture asks.
* The computation suggests the uniform statement Φ_w ⊆ pbr(J(w)) for all w. No type-free proof was found. In types A, B, D and F4 (for the ranks tested) all of Φ_w is even
  obtained from J(w) by the rule of Lemma 1 alone; in H3 this fails for exactly 6 elements w (one root each), so a uniform proof needs more than Lemma 1
  (exploratory floating-point runs, scripts not kept; nothing above depends on them).
* Lean: the statement and some checks of the definitions are formalized (`draft.lean`; the conjecture itself is still `sorry`), see Section 7. Our proof uses the classification of finite Coxeter groups and the theory of
  the geometric representation, which we did not find in Mathlib.
* Prior art: no proof was found by web search or by our search of GitHub and trackers. Zenodo, Semantic Scholar and the Palomar registry could not be searched, and one GitHub query was refused by a rate limit.

## 7. Lean status and type-free reductions

**Status.** There is no Lean proof. `draft.lean` compiles; `theorem solution` is `sorry`. Proved there: positive roots have reflections,
Φ_w ⊆ Φ⁺, A ⊆ pbr(A), monotonicity of pbr, α_i ∈ Φ_{s_i}. The definitions were compared with Section 1 and Definition 3.2 of the paper.

A Lean version of the proof above needs, none of it found in Mathlib:

1. the geometric representation of (W,S): l(w s_i) > l(w) iff w(α_i) > 0, the bijection between positive roots and reflections, positive definiteness for finite W;
2. the classification of finite Coxeter graphs (or at least: a component with a label ≥ 6 has rank 2, one with a label 5 has rank ≤ 4, and the graphs with a label 4 are B_n, F4, I_2(4));
3. joins in the weak order, and Lemma 4;
4. the computation for H3, F4 and H4 inside the kernel (H4: about 270000 palindromes; `native_decide` is not allowed).

**Type-free reductions** (an attempt to avoid 2 and 4; incomplete). Let w = ∨u_i and C = ∪Φ_{u_i}. Call a palindrome for s_β as in (0.1) *strong* if
all roots γ_r and −s_β γ_r (0 ≤ r ≤ l−1) lie in Φ_w. If all of these roots are in Φ_w then they are positive, so the length condition holds.

* *Common left factor.* If g ≤_R u_i for all i, and g^{-1}β has a strong palindrome for the family g^{-1}u_i, then conjugating by g gives a strong palindrome
  for β: letters lie in gΦ_{g^{-1}u_i} ⊆ Φ_{u_i}, and gΦ_{g^{-1}w} ⊆ Φ_w. (The roots of Φ_g are in C.)
* *Smaller joins.* If β ∈ Φ_x, where x < w is the join of a family of elements h with Φ_h ⊆ C, a strong palindrome for x is one for w.
* *Right descents.* Let K = D_R(w), w = y w_0(K). For r ∈ K the root −w(α_r) is in C, since otherwise all u_i ≤ ws_r < w. So y maps the simple roots of K into C,
  and a reduced palindrome in the simple reflections of W_K, conjugated by y, is strong for every β ∈ yΦ_K⁺.
* *Planes.* If β is in the cone of two roots of C, the argument of Section 2, applied in the dihedral reflection subgroup of the plane they span, gives a strong palindrome.

These cover most but not all pairs: with C the union over the canonical joinands of w, 1 element w remains in B3, 5 in H3, 3 in D4, 8 in B4, 51 in F4, none in A5.
We do not have a type-free proof for the remaining ones. `strong.py` (floating point) found a strong palindrome for every pair in A3, B3, H3, A4, B4, D4 and F4.
This suggests that strong palindromes always exist; that is an observation, not a theorem, and nothing in Sections 0-5 uses it. H4 was not tested for strong palindromes.

## References

1. M. Y. Lim, On inversion sets of joins in weak Bruhat order, arXiv:2609.25395v1.
2. Y. Gao, Y. Peng, H. Xu, Bounded joins of biclosed sets, arXiv:2609.27253v2.
3. M. Dyer, On the weak order of Coxeter groups, Canad. J. Math. 71 (2019), 299–336 (cited through 1 and 2).
4. A. Dermenjian, Bruhat preclosure, arXiv:2512.08711 (cited through 1 and 2).
