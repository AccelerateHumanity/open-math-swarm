# Transmuted M-triangle duality for preorder polytopes

**Source.** C. A. Athanasiadis, F. Chapoton, *Polytopes and posets associated to preorders*, arXiv:2605.26916v1, Conjecture 8.2.

**Verdict: already solved (the conjecture is true).** This is not a new result. Two earlier public proofs were found:

1. Principia Math, *Duality for transmuted preorder M-triangles* (MathDB 374967), dated 18 September 2026 in the document. It is present in `PrincipiaMathOrg/math-solutions` at commit `47371706c400c79d06e3fb62190fcf6f7a725c85` (27 October 2026), file `site-backup/mathdb-374967/mathdb-374967-solution.tex`. Method: Stanley reciprocity for a rational cone whose interior lattice points are a translate of all its lattice points, plus Postnikov's lattice point formula.
2. `1337isnot1337/solved-conjectures`, commit `d676ae52308b71d65beac020fb2a1a591a9e6d34` (26 November 2026), `results/athanasiadis-chapoton-transmuted-m/PROOF.md`. Method: Ehrhart–Macdonald reciprocity for weighted Minkowski sums, averaged over geometric variables. That repository itself credits (1) as the prior proof.

We read both and found no gap. The two identities (R), (S) on which (2) rests were also tested exactly on 80 random preorders of size at most 5 (`check_prior.py`, no failure).

**What is added here.** An independent proof by linear algebra, found before we located the two proofs above, and a Lean 4 formalization of statement and proof (`solution.lean`), accepted by our checker as `own_arXiv_2605_26916_Conjecture_8_2_fac5c5c0`. Source (2) makes no Lean claim and (1) contains no formal proof; we did not search exhaustively for another formalization.

## Statement

Let `τ` be a preorder on a finite set `E`, `|E| = n`. `Q_τ` is the set of `x ∈ R^E` with `x_e ≥ 0` and `∑_{e∈I} x_e ≤ |I|` for every order ideal `I`; `P_τ` is the set of its lattice points, ordered componentwise and ranked by `|a|`. Put `M_P(x,y) = ∑_{a≤b} μ(a,b) x^{|a|} y^{|b|}` and `Mbar(x,y) = M((1-y)/(1-xy), 1-xy)`. Then `(xy)^n Mbar(1/x,1/y) = Mbar(y,x)`.

## Proof

Write `s(b)` for the size of the support of `b`, and `X(I)` for the sum of a vector `X` over `I`.

### Step 1. Closed form
`∑_{a≤b} μ(a,b) x^{|a|} = x^{|b|-s(b)} (x-1)^{s(b)}`: the right side `g(b)` is a product over coordinates, and `∑_{b≤c} g(b) = x^{|c|}` because `P_τ` is closed downwards, so Möbius inversion applies. Hence

`Mbar(x,y) = ∑_{b∈P_τ} (1-y)^{|b|-s(b)} (y(x-1))^{s(b)}`,

a polynomial.

### Step 2. Key lemma, for every bipartite graph
Let `L, R` be finite sets and `N(s) ⊆ R` for `s ∈ L`; `N(T)` is the union of the `N(s)`, `s ∈ T`. Let `C` be the set of `c ∈ N^L` with `c(T) + |T| ≤ |N(T)|` for all `T ⊆ L`. Then

`∑_A z^{|A|} (1-z)^{|R|-|A|} = (1-z)^{|L|} ∑_{c∈C} z^{|c|}`,

where `A` runs over the subsets of `R` such that `L` can be matched into `R \ A`. This is the graded form of S. Oh's theorem on cotransversal matroids (arXiv:1005.5586, Prop. 5.6). Here is a self-contained proof.

*Setting.* Let `l_e` (`e ∈ X`, `X` finite) be linear forms on `V = K^d`, `K` a field. A set `B ⊆ X` *spans* if `0` is the only common zero of its forms. For `η ∈ V` let `m(η) = #{e : l_e(η) ≠ 0}`. Define subspaces of the degree `j` forms on `V`:

- `P_j(X)`: the span of `∏_{e∈Y} l_e` over `Y ⊆ X` with `|Y| = j` and `X \ Y` spanning;
- `K_j(X)`: the forms `f` such that `f(x + tη)` has degree `< m(η)` in `t`, for every `η ≠ 0`.

*Claim.* There is an integer polynomial `H` with `∑_{Y : X\Y spans} z^{|Y|}(1-z)^{|X|-|Y|} = (1-z)^d H(z)` and `dim K_j(X) ≤ [z^j]H ≤ dim P_j(X)` for all `j`.

Induction on `|X|`. If `X` is empty then `H = 1` for `d = 0`, and `H = 0` for `d > 0` (then some `η ≠ 0` has `m(η) = 0`, so `K_j = 0`). Let `X = X' ∪ {e}`. If `l_e = 0` nothing changes, except that `P_j` can only grow. If `l_e ≠ 0`, let `W = ker l_e` and let `X'|W` be the restricted forms. Splitting according to `e ∈ Y` or not gives `H(X) = z H(X') + H(X'|W)`.

- *Lower bound.* Restriction to `W` maps `P_j(X)` onto a space containing `P_j(X'|W)`, and its kernel contains `l_e P_{j-1}(X')`.
- *Upper bound.* Restriction maps `K_j(X)` into `K_j(X'|W)`, since `m` does not change for `η ∈ W`. If `f ∈ K_j(X)` vanishes on `W`, then `f = l_e g`. Degrees in `t` add, and `l_e(x+tη)` has degree 1 or 0 according to whether `l_e(η) ≠ 0`; so `g ∈ K_{j-1}(X')`.

*Generic forms.* Let `K = Q(a_{se})`, `V = K^L`, `X = R`, and let `l_e(η)` be the sum of `a_{se} η_s` over the `s` with `e ∈ N(s)`. If `T ⊆ L` is matched into `R` by `f`, the matrix `(a_{s,f(s')})` (zero for non-edges) is invertible: setting `a_{s,f(s)} = 1` and all other variables to 0 gives the identity matrix. Three consequences:

(a) `B ⊆ R` spans if and only if `|T| ≤ |N(T) ∩ B|` for all `T`, i.e. `L` can be matched into `B`. "If" is Hall's theorem with the invertibility. For "only if": when `|N(T) ∩ B| < |T|` there is a nonzero `η` supported on `T` killed by all forms of `B`.

(b) If `η ≠ 0` has support `T`, fewer than `|T|` elements `e ∈ N(T)` satisfy `l_e(η) = 0`. Let `Z` be the set of these and suppose `|Z| ≥ |T|`. If `T` can be matched into `Z`, invertibility gives `η = 0`. Otherwise some nonempty `T' ⊆ T` has `|N(T') ∩ Z| < |T'|`; then `T \ T'` and `Z \ N(T')` satisfy the same hypotheses with `|Z \ N(T')| > |T \ T'|`, and induction on `|T|` gives a contradiction. Hence `m(η) > |N(T)| - |T|`.

(c) If `c ∈ C`, the monomial `x^c` is in `K_{|c|}(R)`: its degree along `η` is at most `c(T) ≤ |N(T)| - |T| < m(η)`. Conversely, if `R \ Y` spans, every monomial `x^c` of `∏_{e∈Y} l_e` has `c(T) ≤ |N(T) ∩ Y|`, and `|T| ≤ |N(T) \ Y|` by (a), so `c ∈ C`.

By (c), `P_j(R) ⊆ span{x^c : c ∈ C, |c| = j} ⊆ K_j(R)`. With the claim, `[z^j]H = #{c ∈ C : |c| = j}`. By (a) this is the lemma.

### Step 3. Symmetry
Let `F(u,v)` be the sum of `u^{|S|} v^{|A|}` over the pairs `S, A ⊆ E` with `|S∩I| + |A∩I| ≤ |I|` for all order ideals `I`. Clearly `F(u,v) = F(v,u)`.

Fix `S` and apply Step 2 with `L = S`, `R = E`, `N(s) = {e : e ≤ s}`. Since `N(T)` is the order ideal generated by `T`, `S` can be matched into `E \ A` exactly when `(S,A)` is such a pair, and `c ∈ C` exactly when `b = c + 1_S` (with `b = 0` off `S`) is in `P_τ`. With `z = v/(1+v)` this gives

`F(u,v) = ∑_{b∈P_τ} u^{s(b)} v^{|b|-s(b)} (1+v)^{n-|b|}`.

By Step 1,

- `(xy)^n Mbar(1/x,1/y) = x^n F((1-x)/x, y-1)`,
- `Mbar(y,x) = x^n F(y-1, (1-x)/x)`,

and the two right sides agree by symmetry. ∎

## Verification
- `solution.lean`: complete formal proof, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only. The formal statement asserts that a polynomial `Mbar ∈ Z[x,y]` equal to the transmuted M-triangle exists and satisfies the identity in `Q(x,y)`. The M-triangle uses Mathlib's Möbius function and `grade`; `P_τ` is defined from the real polytope.
- `check.py`: the lemma on 500 random bipartite graphs, the dimensions of `P_j` in 352 cases (random matrices mod p), and the conjecture itself, from the Möbius function at random rational points, on 59 random preorders. No failure.
- `check_prior.py`: the identities used in the earlier proof (2).

## What remains uncertain
Zenodo, the Palomar registry and Semantic Scholar could not be opened from the machine used, so still earlier proofs may exist. Conjecture 8.1 (existence of a lattice `L_τ`) is not addressed.

## References
- C. A. Athanasiadis, F. Chapoton, arXiv:2605.26916.
- Principia Math, MathDB 374967 (see above).
- `1337isnot1337/solved-conjectures`, issue 425 and the commit above.
- S. Oh, *Generalized permutohedra, h-vectors of cotransversal matroids and pure O-sequences*, EJC 20(3) (2013) P14, arXiv:1005.5586.
- W. Thawinrak, *On support enumerators of polymatroids*, arXiv:2611.35499; Z. Dai et al., arXiv:2608.16037 (one-variable support enumerators).
