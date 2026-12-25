# Order continuous orthogonally additive operators are order bounded

**Source.** A. Uyar, *Order Boundedness of Order Continuous Orthogonally Additive Operators*, arXiv:2610.17846v1 (13 Oct 2026), Open Problem 3.10.

**Verdict.** The answer is **yes**: the assumption on X in Theorem 3.9 can be removed. The proof below is complete, and statement and proof are formalised in Lean 4 / Mathlib in `solution.lean` (checker id `own_arXiv_2610_17846_Open_Problem_3_10_4fb74fd0`; axioms `propext`, `Classical.choice`, `Quot.sound`).

## Statement and conventions

> Can the assumption that X has a cofinal family of projection bands be removed from Theorem 3.9? In other words, is every order continuous orthogonally additive operator between arbitrary Riesz spaces necessarily order bounded?

As throughout the paper, Riesz spaces are Archimedean. T : X → Y is *orthogonally additive* if T(x+y) = T(x)+T(y) whenever |x| ∧ |y| = 0. A net (x_α) *order converges* to x if there is a net z_β ↓ 0, possibly with another index set, such that for each β there is α₀ with |x_α − x| ≤ z_β for all α ≥ α₀. T is *order continuous* if x_α → x implies T(x_α) → T(x), and *order bounded* if it maps order bounded sets to order bounded sets. Nets are indexed by directed preordered sets (Kelley). Order limits are unique and additive.

**Theorem.** Let X, Y be Archimedean Riesz spaces and T : X → Y orthogonally additive and order continuous. Then T is order bounded.

Known before: X with a cofinal family of projection bands (Theorem 3.9 of the source); linear T (Abramovich–Sirotkin, as cited in the source).

## Proof

We use: if a, b, c ≥ 0 and b ∧ c = 0, then (a+b) ∧ c = a ∧ c. This holds because (a+b) ∧ c ≤ a ∧ c + b ∧ c.

**Step 1 (splitting).** *Let p, z ≥ 0 and V = {v ≥ 0 : v ∧ p = 0}. The net s(n,v) = z ∧ np + z ∧ v, indexed by ℕ × V, increases to z.*

V is directed, since it is closed under sums. The two summands are disjoint, so s(n,v) is their supremum and is ≤ z; clearly it is increasing. Let h ≥ 0 satisfy s(n,v) ≤ z − h for all n, v (a general lower bound l of the differences z − s(n,v) is replaced by l⁺, as those differences are ≥ 0).

- Put q = h ∧ p. Then kq ≤ z for every k. Indeed, if kq ≤ z, then kq ≤ z ∧ kp = s(k,0) ≤ z − h, so (k+1)q ≤ z − h + q ≤ z. As X is Archimedean, q = 0, that is, h ⊥ p.
- Hence kh ∈ V for every k. If kh ≤ z, then kh = z ∧ kh = s(0,kh) ≤ z − h, so (k+1)h ≤ z. Thus kh ≤ z for all k, and h = 0.

So z − s(n,v) ↓ 0.

**Step 2 (T is a valuation on X₊).** *For x, y ≥ 0, T(x∨y) + T(x∧y) = T(x) + T(y).*

Put p = x∨y − y = (x−y)⁺ and m = x∨y − x = (y−x)⁺. Then p ∧ m = 0, x = x∧y + p, y = x∧y + m, x∨y = x + m = y + p. Take V for this p. By Step 1, order continuity and orthogonal additivity, for each z ≥ 0

  T(z) = o-lim over (n,v) of [ T(z ∧ np) + T(z ∧ v) ].

Since m ∧ np = 0 and p ∧ v = 0,

  (x∨y) ∧ np = x ∧ np,  y ∧ np = (x∧y) ∧ np,  (x∨y) ∧ v = y ∧ v,  x ∧ v = (x∧y) ∧ v.

So the net for x∨y plus the net for x∧y equals, term by term, the net for x plus the net for y. All four use the same index set. Uniqueness of order limits gives the claim.

**Step 3 (local bound).** *Let e ≥ 0 and a ∈ X. There are n ∈ ℕ and w ∈ Y with |T(z)| ≤ w whenever |z − a| ≤ e/(n+1).*

Index a net by the pairs (n,z) with |z − a| ≤ e/(n+1), preordered by the first coordinate, with value z at (n,z). The index set is directed, and the net order converges to a, because e/(n+1) ↓ 0. So T(z) → T(a) in order; in particular there are u ∈ Y and (n₀,z₀) with |T(z) − T(a)| ≤ u for all (n,z) with n ≥ n₀. Take n = n₀ and w = u + |T(a)|.

**Step 4 (T is order bounded on [0,e]).** Let S be the set of s ∈ [0,1] for which T([0,se]) is order bounded. Then 0 ∈ S. Let c = sup S, and take n, w from Step 3 for a = ce; put r = 1/(n+1). Choose s ∈ S with c − r < s ≤ c, let w′ bound |T| on [0,se], and put t = min(1, c+r). For 0 ≤ x ≤ te:

- (c−r)e ≤ se ≤ x ∨ se ≤ (c+r)e, so |x ∨ se − ce| ≤ re and |T(x ∨ se)| ≤ w;
- 0 ≤ x ∧ se ≤ se, so |T(x ∧ se)| ≤ w′.

By Step 2, T(x) = T(x ∨ se) + T(x ∧ se) − T(se), so |T(x)| ≤ w + w′ + |T(se)|. Hence t ∈ S and t ≤ c. As c < c + r, this forces t = 1, so 1 ∈ S.

**Step 5 (signed elements).** An order bounded set lies in [−e,e] for some e ≥ 0. For |x| ≤ e we have T(x) = T(x⁺) + T(−x⁻), as x⁺ ⊥ x⁻, with x⁺, x⁻ ∈ [0,e]. Apply Step 4 to T and to z ↦ T(−z), which is again orthogonally additive and order continuous. ∎

## Remarks

1. **Choice.** The proof above appears to use no form of the axiom of choice: every net is defined explicitly, and only finitely many existential statements are instantiated. It would therefore also answer Open Problem 3.11 of the source (is Theorem 3.9 provable in ZF?) affirmatively. This remark was checked by hand only. The Lean proof uses Mathlib, which assumes choice, and gives no evidence on it.
2. **The Archimedean property of X is needed.** On X = ℝ² with the lexicographic order and Y = ℝ, let T(t,s) = 1/t for t > 0 and T(t,s) = 0 otherwise. X is totally ordered, so T(0) = 0 makes T orthogonally additive. If z_β ↓ 0 in X, some z_β has first coordinate 0 (otherwise (0,1) would be a lower bound), so an order convergent net eventually has constant first coordinate, and T is order continuous. But T is unbounded on [0,(1,0)]. This is outside the paper's conventions. It was checked by hand and is not in the Lean file.

## The Lean statement

`solution.lean` defines the Archimedean property (inf of e/(n+1) is 0 for each e ≥ 0), disjointness, orthogonal additivity, order convergence of nets, order continuity and order boundedness as in the paper. X and Y may live in different universes. In the definition of order continuity the nets are indexed by types in the universe of X, which only weakens the hypothesis on T. The lemma `OrderTendsto.of_any_universe` shows that the universe of the dominating net is irrelevant.

## Prior art and what remains uncertain

Searched on 2026-12-25: web searches by content, title and author, and our local copies of trackers and recent arXiv papers. Only the source itself was relevant, and no earlier solution was found. Not searched: GitHub issues (rate limit), Zenodo, Palomar and Semantic Scholar (blocked). The paper of Mykhaylyuk and Popov (Results Math. 77 (2022), Art. 209) could not be opened and is known here only through the source. Novelty is therefore not certain, and neither is the novelty of the valuation identity in Step 2.

## References

- A. Uyar, arXiv:2610.17846v1 (read in full up to Theorem 3.14).
- Y. Abramovich, G. Sirotkin, on order convergence of nets (reference [2] of the source; cited through the source, not opened).
- V. Mykhaylyuk, M. Popov, *ε-shading operator on Riesz spaces and order continuity of orthogonally additive operators*, Results Math. 77 (2022), Art. 209 (not opened).
