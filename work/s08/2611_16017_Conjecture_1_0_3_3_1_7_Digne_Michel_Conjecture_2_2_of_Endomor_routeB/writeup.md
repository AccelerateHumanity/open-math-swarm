# All good roots of the full twist are conjugate (twisted case included)

**Source.** Conjecture 1.0.3 = 3.1.7 of arXiv:2611.16017 ("On the Broué–Digne–Michel conjectures: disjointness of the cohomology groups"), quoted there from Digne–Michel, *Endomorphisms of Deligne–Lusztig varieties* (2006), Conjecture 2.2.

**Verdict.** Claimed proof, for every finite Coxeter group and every diagram automorphism. Paper proof only: there is no Lean proof, only a compiled Lean statement (`draft.lean`). It has not been read by an outside expert.

## 1. Statement

(W,S) is a finite Coxeter group with N reflections (a Weyl group in the source), δ an automorphism of W preserving S, B = Br_W the Artin braid group, w ↦ **w** the canonical lift W → B, w₀ the longest element, FT = **w₀**². Length is extended to W⋊⟨δ⟩ by l(xδ^j) = l(x). For d ≥ 1 and c ∈ W, cδ is a *good root* if

- (a) (**c**δ)^d = FT·δ^d in B⋊⟨δ⟩, and
- (b) l((cδ)^i) = i·l(cδ) for 1 ≤ i ≤ ⌊d/2⌋.

**Theorem.** If cδ and c'δ are good roots for the same d, there is g ∈ B with g(**c**δ)g⁻¹ = **c'**δ.

Previously known: δ = 1 (Bessis, *Finite complex reflection arrangements are K(π,1)*, Theorem 12.4(ii)). The proof below is independent of that theorem and does not use asphericity. It uses Brieskorn's presentation of π₁(V_reg/W) and standard facts on finite reflection groups.

**Idea.** Join C, wC, w²C, … (w = cδ) by a w-equivariant closed curve u in the real space with u(t+1/2) = −u(t), crossing every hyperplane exactly once per half period. An explicit integral formula deforms a complexification of u, inside the complement of the hyperplanes and w-equivariantly, to the rotation t ↦ e^{2πit}v, where v is the first Fourier coefficient of u. So **c**δ is conjugate to the class of a rotation of a regular eigenvector, and Springer theory finishes the proof.

## 2. Setting

V is the real reflection representation with W-invariant scalar product and unit simple roots α_s; δ acts isometrically by α_s ↦ α_{δ(s)}. Φ is the set of unit roots, C the open fundamental chamber (all α_s > 0), so δC = C. For α ∈ Φ write α(z) = ⟨z,α⟩, extended C-linearly. V_reg = {z ∈ V_C : α(z) ≠ 0 for all α ∈ Φ}. For c ∈ W, l(c) is the number of hyperplanes separating C and cC = cδC. If N = 0 there is nothing to prove, so let N > 0.

**Braid group as paths.** Fix ∗ ∈ C with δ∗ = ∗ (average a δ-orbit). Let E be the set of pairs (w,p), w ∈ W⋊⟨δ⟩, p a homotopy class of paths in V_reg from ∗ to w∗, with product (w,p)(w',p') = (ww', p·w(p')). By Brieskorn, B is identified with the subgroup of pairs with w ∈ W, the generator **s** being (s,λ_s), where λ_s goes from ∗ to s∗ with α_s(λ_s) turning counterclockwise by a half turn (through i·R_{>0}) and Re α(λ_s) > 0 for the other positive roots α. The element (δ, const) acts on B by conjugation as δ does, so E = B⋊⟨δ⟩.

For w ∈ W⋊⟨δ⟩ and a path η in V_reg from y to wy, choose a path q from ∗ to y and let [w;η] be the B-conjugacy class of (w, q·η·w(q)⁻¹). Another choice q' changes this element by conjugation by (1, q'q⁻¹) ∈ B. Two facts:

- **(H)** If η_s (0 ≤ s ≤ 1) is a continuous family of paths in V_reg, η_s from y_s to wy_s, then [w;η_0] = [w;η_1]. (Use q_1 = q_0·(s ↦ y_s).)
- **(T)** For g ∈ W, [w;η] = [gwg⁻¹; gη]. (Conjugate by (g,r), r any path from ∗ to g∗; the new connecting path is r·g(q).)

**Lemma 0.** Let c ∈ W and let Y_c be the set of z ∈ V_C such that for every α ∈ Φ positive on C: if α > 0 on cC then Re α(z) > 0; if α < 0 on cC then α(z) ∉ −i·R_{≥0}. If λ is a path in Y_c from a point y with Re y ∈ C to wy, where w = cδ, then [w;λ] is the class of **c**δ.

*Proof.* Any two paths in Y_c with the same endpoints, whose real parts lie in C and in cC, are homotopic in V_reg. Indeed take y₀ ∈ C. Adding iMs·y₀ (0 ≤ s ≤ 1) keeps points in Y_c, because imaginary parts of positive roots only increase. For M large the shifted path lies in V + iC, which is convex and contained in V_reg. So each path is homotopic to (vertical segment)·(path in V+iC)·(vertical segment), and the middle parts are homotopic by convexity.

Let s₁…s_k be a reduced word of c. The path of **c** is λ_{s₁}·s₁(λ_{s₂})·…. Its i-th piece crosses only the hyperplane of β = s₁…s_{i−1}(α_{s_i}), a positive root since the word is reduced, and there β makes a counterclockwise half turn from positive to negative. The k roots β are distinct and are exactly the positive roots negative on cC. So this path lies in Y_c, and it represents (c,·)(δ,const) = **c**δ. Finally C+iV and cC+iV are convex and contained in Y_c; joining ∗ to y by q in C+iV, the path q·λ·w(q)⁻¹ lies in Y_c and goes from ∗ to w∗ = c∗, so it is homotopic to the path of **c**. ∎

## 3. Consequences of being a good root

Let w = cδ be a good root, σ = δ^d.

- Mapping (a) to W⋊⟨δ⟩ gives w^d = σ. So w commutes with σ and preserves V^σ, and w^d = 1 on V^σ.
- The length homomorphism B → Z is δ-invariant, so (a) gives d·l(c) = 2N.
- d ≥ 2, since d = 1 would give l(c) = 2N > N.
- C ∩ V^σ ≠ ∅: average a σ-orbit in C.

**Lemma 1.** There is a continuous piecewise linear u : R → V^σ with u(0) ∈ C and

1. u(t+1/d) = w·u(t) and u(t+1/2) = −u(t);
2. for each α ∈ Φ, f(t) = α(u(t)) has exactly one zero in each half-open interval of length 1/2, and changes sign there;
3. on [0,1/d], α(u(t)) has exactly one zero if the hyperplane of α separates C and cC, and none otherwise.

*Proof.* Take p₀ ∈ C ∩ V^σ.

*d even.* By (b), l(w^{d/2}) = (d/2)(2N/d) = N, so w^{d/2}C = −C. Put p = p₀ − w^{d/2}p₀ ∈ C ∩ V^σ. As w^d = 1 on V^σ, w^{d/2}p = −p. Let u(j/d) = w^j p, linear in between. The equivariance is clear, and u(t+1/2) = w^{d/2}u(t) = −u(t), since u(t) is a combination of the vectors w^j p, each negated by w^{d/2}. The segment from w^j p to w^{j+1}p joins points of open chambers w^jC, w^{j+1}C, so it crosses exactly the l(c) = 2N/d hyperplanes separating them, once each. On [0,1/2] the total number of (hyperplane, crossing) pairs is (d/2)(2N/d) = N.

*d odd.* Then d ≥ 3; put h = (d−1)/2 and τ = −w^{−h}. On V^σ: τ² = w^{−2h} = w^{1−d} = w, and τ^d = −(w^d)^{−h} = −1. Put p = p₀ and u(j/(2d)) = τ^j p, linear in between. So u(t+1/(2d)) = τu(t), which gives (1). The hyperplanes separating C and τC = −w^{−h}C are those that do not separate C and w^{−h}C; their number is N − l(w^{−h}) = N − l(w^h) = N − h·2N/d = N/d by (b). Since τ permutes chambers and hyperplanes, each segment τ^jp → τ^{j+1}p crosses exactly N/d hyperplanes, once each. The total on [0,1/2] is d·N/d = N.

*Both cases.* The nodes lie in open chambers, so f vanishes at no node, and every zero of f is a transversal crossing inside a segment. Since f(1/2) = −f(0) ≠ 0, each hyperplane is crossed at least once on [0,1/2]. There are N hyperplanes and N crossings, so each is crossed exactly once. By f(t+1/2) = −f(t) this gives (2). As 1/d ≤ 1/2, there is at most one zero on [0,1/d], and u(0) ∈ C, u(1/d) ∈ cC, which gives (3). ∎

## 4. The homotopy

For 0 ≤ s ≤ 1 and t ∈ R put

G_s(t) = (1−s)·( u(t) − i∫_0^{1/2} u(t+r)dr ) + s∫_0^{1/2} u(t+r)e^{−2πir}dr ∈ V_C.

It is continuous in (s,t), and G_s(t+1/d) = wG_s(t), G_s(t+1/2) = −G_s(t).

**Lemma 2.** G_s(t) ∈ V_reg for all s, t.

*Proof.* Let α ∈ Φ, f = α∘u, g = α(G_s(t)). By Lemma 1, replacing α by −α, we may take f > 0 on (t₀,t₀+1/2), f(t₀) = 0. By antiperiodicity in t we may take t = t₀+a, 0 ≤ a < 1/2.

If a = 0, then f(t) = 0 and Im g = −(1−s)∫_0^{1/2}f(t+r)dr − s∫_0^{1/2}f(t+r)sin(2πr)dr < 0.

Let 0 < a < 1/2. Put K(r) = −i(1−s)sgn(r) + s·e^{−2πir} for 0 < |r| < 1/2. Since K(r+1/2) = −K(r) for −1/2 < r < 0 and f is antiperiodic, the integration interval (0,1/2) may be moved to (−a,1/2−a):

g = (1−s)f(t) + ∫_{−a}^{1/2−a} f(t+r)K(r)dr, with f(t+r) > 0 on the open interval.

Let y = −s·cos(2πa)/((1−s)+s·sin(2πa)) (positive denominator) and L(z) = Re z + y·Im z. For φ ∈ (0,π) let R(φ) = s·cos φ/((1−s)+s·sin φ). Its derivative is −s((1−s)sin φ + s)/((1−s)+s·sin φ)², so R is strictly decreasing if s > 0. Also R(2πa) = −y and R(π−2πa) = y.

- For r = −φ/2π, 0 < φ < 2πa: L(K(r)) = ((1−s)+s·sin φ)(R(φ)+y) > 0.
- For r = φ/2π, 0 < φ < π−2πa: L(K(r)) = ((1−s)+s·sin φ)(R(φ)−y) > 0.

So for s > 0, L(g) = (1−s)f(t) + ∫ f(t+r)L(K(r))dr > 0. For s = 0, y = 0 and L(g) = Re g = f(t) > 0. Hence g ≠ 0. ∎

**Lemma 3.** Let v = ∫_0^{1/2}u(r)e^{−2πir}dr and ζ = e^{2πi/d}. Then v ∈ V_reg, wv = ζv, and the B-conjugacy class of **c**δ is [w; ρ_v], with ρ_v(t) = e^{2πit}v, 0 ≤ t ≤ 1/d.

*Proof.* u(r)e^{−2πir} is 1/2-periodic, so G_1(t) = ∫_t^{t+1/2}u(r)e^{−2πi(r−t)}dr = e^{2πit}v. Lemma 2 gives v ∈ V_reg, and wG_1(0) = G_1(1/d) gives wv = ζv. By Lemma 2 and (H), [w;G_0|[0,1/d]] = [w;ρ_v].

It remains to see that G_0|[0,1/d] satisfies Lemma 0. Its real part is u, with u(0) ∈ C, and it goes from G_0(0) to wG_0(0). Let α be positive on C. If α > 0 on cC, then α∘u > 0 on [0,1/d] by Lemma 1(3). If α < 0 on cC, then α∘u vanishes only at one t₀ ∈ (0,1/d), going from positive to negative; it is negative on (t₀,t₀+1/2), so Im α(G_0(t₀)) = −∫_0^{1/2}α(u(t₀+r))dr > 0. So the path stays in Y_c. ∎

## 5. End of the proof

**Lemma 4** (Springer, *Regular elements of finite reflection groups*, Theorem 6.4; proof included). If w, w' ∈ Wδ have eigenvectors v, v' ∈ V_reg for the same eigenvalue ζ, there is g ∈ W with gwg⁻¹ = w'.

*Proof.* Choose homogeneous generators f_1,…,f_n of the W-invariant polynomials on V_C with f_i(δz) = ε_i f_i(z), and let d_i = deg f_i. Let J = {i : ε_i ≠ ζ^{d_i}}, a = n − |J|, Z = {f_i = 0 for all i ∈ J}. If xz = ζz with x ∈ Wδ, then ε_i f_i(z) = f_i(xz) = ζ^{d_i}f_i(z), so z ∈ Z. If z ∈ Z, then f_i(ζz) = f_i(δz) for all i, so ζz ∈ Wδz. Hence Z is the finite union of the subspaces E_x = ker(x−ζ), x ∈ Wδ. All irreducible components of Z have dimension ≥ a, and the map F = (f_i)_{i∉J} : Z → C^a is finite. So each component has dimension a and is mapped by F onto C^a.

E_w lies in a component E_x. Then xv = ζv = wv, so w⁻¹x ∈ W fixes the regular vector v, and x = w. So E_w is a component, and likewise E_{w'}. Choose z ∈ E_{w'} with F(z) = F(v). All f_i agree at z and v (those in J vanish), so z = gv with g ∈ W; z is regular. Now gwg⁻¹z = ζz = w'z and both elements lie in Wδ, so gwg⁻¹ = w'. ∎

*Proof of the theorem.* Let w = cδ, w' = c'δ be good roots for the same d. By Lemma 3 their classes are [w;ρ_v] and [w';ρ_{v'}], with v, v' regular eigenvectors for the same ζ = e^{2πi/d}. Take g from Lemma 4. By (T), [w;ρ_v] = [w';ρ_{gv}], and gv ∈ ker(w'−ζ) ∩ V_reg. This set also contains v', and it is the complement of finitely many proper complex hyperplanes in a complex vector space, so it is path connected. Along a path y_s in it from gv to v', ρ_{y_s} runs in V_reg from y_s to ζy_s = w'y_s, so (H) gives [w';ρ_{gv}] = [w';ρ_{v'}]. So **c**δ and **c'**δ are conjugate under B. ∎

**Remarks.**

1. Condition (a) was used only through w^d = δ^d and l(c) = 2N/d; condition (b) only for i = ⌊d/2⌋.
2. By [Broué–Michel 1997, Théorèmes 3.17 and 6.8], quoted as Theorem 3.1.6 in arXiv:2611.16017, every root of the full twist is conjugate under B to a good one. With that result, all d-th roots cδ (c ∈ W) of the full twist are conjugate. I did not re-prove that theorem.
3. The weak point of the sketch I started from (d odd, δ^d ≠ 1) disappears because u is chosen inside V^{δ^d}.

## 6. Computer checks (not part of the proof)

- `check_homotopy.py`: for A2, 2A2, 2A3, 2A4, 2A5, A4, D4, 2D4, 3D4, 2D5, 2B2, 2G2, 2I2(5), 2F4, H3 and two swapped products A2×A2, for all d and all good candidates (elements with w^d = δ^d, l(c) = 2N/d and (b)), with one random p each, it checks numerically on a grid: the node relations of Lemma 1, one sign change per half period, α(G_s(t)) ≠ 0 for 7 values of s, wv = ζv with v regular, and conjugacy under W. All passed. A first version stopped on 2A2, d = 2, because its zero counter counted a zero lying exactly on a grid point twice; the counter was corrected.
- `braid_check.py`: an independent computation in the braid monoid (normal forms) for twisted A2, A3, A4, A5 and every d: all good roots are conjugate. This includes twisted A5, d = 3, where δ^d ≠ 1.

## 7. Lean

`draft.lean` compiles with the checker's Mathlib. It contains the full statement (Artin group by presentation, δ, semidirect products, canonical lift, good roots) and one `sorry` for the proof. The missing ingredient in Mathlib is Brieskorn's theorem B ≅ π₁(V_reg/W), or a combinatorial replacement for (H).

## 8. What was and was not checked in the literature

Searched: `cloud/prior.py` (GitHub partly rate limited; Zenodo, the Palomar registry and Semantic Scholar blocked) and three web searches. No proof of the twisted case was found. Read: the relevant sections of arXiv:2611.16017, of arXiv:1110.4863 (Section 8) and Theorem 12.4 of arXiv:math/0610777. Not opened: Digne–Michel 2006, Broué–Michel 1997, Springer 1974, Brieskorn 1971; they are cited from knowledge or through the papers above.

## References

- arXiv:2611.16017.
- F. Digne, J. Michel, Endomorphisms of Deligne–Lusztig varieties, Nagoya Math. J. 183 (2006).
- F. Digne, J. Michel, Parabolic Deligne–Lusztig varieties, arXiv:1110.4863.
- M. Broué, J. Michel, Sur certains éléments réguliers des groupes de Weyl et les variétés de Deligne–Lusztig associées (1997).
- D. Bessis, Finite complex reflection arrangements are K(π,1), Ann. of Math. 181 (2015), arXiv:math/0610777.
- T. A. Springer, Regular elements of finite reflection groups, Invent. Math. 25 (1974).
- E. Brieskorn, Die Fundamentalgruppe des Raumes der regulären Orbits einer endlichen komplexen Spiegelungsgruppe, Invent. Math. 12 (1971).
