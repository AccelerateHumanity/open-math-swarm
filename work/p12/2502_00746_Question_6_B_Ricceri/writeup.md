# Question 6 of B. Ricceri (arXiv:2502.00746): negative in general, with a criterion

## Source and statement

N. N. Thieu, N. D. Yen, *The Hartman-Stampacchia Theorem and the Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions*, arXiv:2502.00746v1, Section 4.5.

**Question 6.** Let E be a (real) normed space and F ⊂ E a linear subspace with dim(F) = ∞. Does there exist a continuous mapping ψ : E → E* and a linear and continuous operator φ : E → E* satisfying

- (a3) for every y ∈ E there exists x ∈ F with ψ(y)(x) ≠ 0;
- (b3) for every x ∈ F \ {0} there exists y ∈ E with φ(y)(x) ≠ 0;

such that sup_{y∈E} ‖φ(y) − ψ(y)‖ < +∞?

Known: yes if E is a Hilbert space (Theorem 4.6 there). The paper then says "The question remains open if E is not a Hilbert space."

## Results

Read as a question about every pair (E, F), the answer is **no**. This part is checked in Lean (`solution.lean`).

**Theorem 1.** Let Γ be an uncountable set and E = F = c₀(Γ), a Banach space. No continuous linear φ : E → E* satisfies (b3). So no pair (ψ, φ) as in Question 6 exists.

The next two statements say when the answer is yes. They are proved below on paper and are **not** formalized.

**Theorem 2.** For a real normed space E and a subspace F with dim F = ∞, the following are equivalent:

1. a pair (ψ, φ) as in Question 6 exists;
2. some continuous linear φ : E → E* satisfies (b3);
3. some continuous linear S : E → E* is injective on F.

**Corollary 3.** The answer is yes whenever F is separable (E arbitrary). By (3) with S the Riesz isomorphism it is also yes when E is a Hilbert space, which is Theorem 4.6 of the paper.

## Proof of Theorem 1

Let B(y, x) = φ(y)(x), so |B(y, x)| ≤ ‖φ‖‖y‖‖x‖. Let e_γ be the unit vectors.

*Signs.* For vectors v_1, …, v_n in a real inner product space there are signs ε_i with ‖Σ ε_i v_i‖² ≥ Σ ‖v_i‖². Induct on n: when adding v, choose its sign so that its inner product with the previous sum is ≥ 0.

*Square sums.* Let S, T ⊂ Γ be finite. Apply the sign lemma to v_β = (B(e_β, e_γ))_{γ∈T} ∈ ℓ₂(T), β ∈ S. With y = Σ_{β∈S} ε_β e_β this gives

Σ_{β∈S} Σ_{γ∈T} B(e_β, e_γ)² ≤ Σ_{γ∈T} B(y, e_γ)².

Apply the lemma again to the real numbers B(y, e_γ), γ ∈ T. With x = Σ_{γ∈T} δ_γ e_γ the right side is ≤ B(y, x)². Since ‖x‖, ‖y‖ ≤ 1, this is ≤ ‖φ‖².

*Conclusion.* The family (B(e_β, e_γ)²) over Γ × Γ is therefore summable, so only countably many pairs (β, γ) have B(e_β, e_γ) ≠ 0. As Γ is uncountable, some γ has B(e_β, e_γ) = 0 for all β. The functional y ↦ B(y, e_γ) is continuous and vanishes on the span of the e_β, which is dense in c₀(Γ), so φ(y)(e_γ) = 0 for all y. Since e_γ ∈ F \ {0}, (b3) fails. ∎

## Proof of Theorem 2

(1) ⇒ (2) is trivial. (2) ⇔ (3): the formula S(x)(y) = φ(y)(x) defines a bounded linear operator from the other one, and (b3) says exactly that S(x) ≠ 0 for x ∈ F \ {0}.

(2) ⇒ (1). Let T : E → F*, Ty = φ(y)|_F, a continuous linear map.

*Step 1.* F* is an infinite-dimensional normed space, so there is a continuous fixed-point-free self-map f of its closed unit ball (the fact the paper uses in Theorem 4.5). Put f̃(z) = f(z) for ‖z‖ ≤ 1 and f̃(z) = f(z/‖z‖) for ‖z‖ > 1. Then f̃ : F* → F* is continuous, ‖f̃‖ ≤ 1, and f̃(z) ≠ z for all z: for ‖z‖ > 1 because ‖f̃(z)‖ ≤ 1 < ‖z‖.

*Step 2 (lifting).* There is a continuous s : F* → E* with s(z)|_F = f̃(z) and ‖s(z)‖ ≤ 2. Put Φ(z) = {e* ∈ E* : e*|_F = f̃(z), ‖e*‖ ≤ 2}. These sets are closed and convex, and nonempty by Hahn-Banach. Φ is lower semicontinuous: let e₀ ∈ Φ(z₀), let z be close to z₀, and let δ = ‖f̃(z) − f̃(z₀)‖ ≤ 1. Take Hahn-Banach extensions u of f̃(z) − f̃(z₀) with ‖u‖ = δ, and e₁ of f̃(z) with ‖e₁‖ ≤ 1. Then e = (1−δ)(e₀+u) + δe₁ restricts to f̃(z), has ‖e‖ ≤ (1−δ)(2+δ) + δ = 2 − δ² ≤ 2, and satisfies ‖e − e₀‖ ≤ (1−δ)δ + 3δ → 0 as z → z₀. Since F* is metrizable, hence paracompact, and E* is a Banach space, Michael's selection theorem gives s.

*Step 3.* Let ψ(y) = φ(y) − s(Ty). It is continuous and ‖φ(y) − ψ(y)‖ ≤ 2. Also ψ(y)|_F = Ty − f̃(Ty) ≠ 0, which is (a3). ∎

*Remark.* If T is not onto F*, a constant works: take g ∈ F* outside T(E), extend it to g̃ ∈ E*, and put ψ = φ − g̃.

## Proof of Corollary 3

Let (d_n) be dense in F. By Hahn-Banach choose x_n* ∈ E* with ‖x_n*‖ ≤ 1 and x_n*(d_n) = ‖d_n‖. These separate the points of F: if x_n*(x) = 0 for all n, then ‖d_n‖ = x_n*(d_n − x) ≤ ‖d_n − x‖ for all n, and d_n → x along a subsequence gives x = 0.

E is infinite-dimensional, so it contains a biorthogonal sequence: y_m ∈ E, y_n* ∈ E*, y_n*(y_m) = 0 for m ≠ n and ≠ 0 for m = n. Scale so that ‖y_n*‖ = 1. Put S(x) = Σ 2^{-n} x_n*(x) y_n*, which converges absolutely and is bounded. If x ∈ F and S(x) = 0, evaluating at y_m gives x_m*(x) = 0 for all m, so x = 0. Thus S is injective on F and Theorem 2 applies. Here the operator T is a norm limit of finite-rank operators, hence compact, hence not onto the infinite-dimensional Banach space F*, so the remark suffices and no selection theorem is needed. ∎

## Verification

`solution.lean` proves `¬ Statement`, where `Statement` is the affirmative answer for all real normed spaces E (in `Type`) and all subspaces F that are not finite-dimensional. The proof uses E = c₀(Γ) with Γ the set of reals with the discrete topology, and F = E. The checker accepted it (id `own_arXiv_2502_00746_Question_6_25cbe74e`); it uses only the standard axioms propext, Classical.choice and Quot.sound.

## What remains uncertain

- Interpretation: the question is read as "for every E and F". The paper's own partial answer (a yes for a class of spaces) fits this reading. Theorem 2 covers the reading "for which E, F".
- Theorem 2 and Corollary 3 have not been formalized or refereed.
- Prior art: no later answer was found by web search or in the public trackers searched. GitHub was searched for the arXiv number, but the searches by content were refused by rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be opened. The mathematical ingredients are standard, and it is well known that operators from c₀(Γ) to ℓ₁(Γ) are very restricted.

## Correction (December 25, 2026): follows from known results

Lemma 12.2 of S. Janson, S. Kaijser, 'Higher moments of Banach space valued random variables', Mem. Amer. Math. Soc. 238 (2015), gives the same example: https://arxiv.org/abs/1208.4272

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- N. N. Thieu, N. D. Yen, arXiv:2502.00746.
- E. Michael, Continuous selections I, Ann. of Math. 63 (1956) (cited from memory, for the selection theorem).
