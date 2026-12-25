# Conjecture 5.2 of arXiv:2611.06318 is false as stated

**Source.** R. Ben Belgacem, M. Majdoub, *Critical decay and amplitude threshold for a porous medium
equation with a singular weighted source*, arXiv:2611.06318v2, Conjecture 5.2.

**Verdict.** Disproved, for every admissible choice of `N, m, σ, p`. An explicit datum is
`u₀(x) = A (c + |x|^{σ+2})^{-1/(p-m)}`, `c > 0`.
The counterexample is elementary. It uses the paper's comparison Lemma 2.4 and nothing else from the paper
beyond the definition of the solution (Assumption 2.1). It does not touch the idea behind the conjecture,
that data close enough to `S` at infinity should be attracted to `S`; that corrected question stays open.

## Setting and statement

`N ≥ 3`, `m > 1`, `-2 < σ < 0`, `u_t = Δu^m + |x|^σ u^p` on `R^N`. Put
`θ = σ+2 ∈ (0,2)`, `α = α_c = θ/(p-m)`, `a = αm`, `q = p/m`, so `a(q-1) = θ`, and `κ = a(N-2-a)`.
For `p > p_c = m(σ+N)/(N-2)` one has `κ > 0`, and `S = A|x|^{-α}` with `A^{p-m} = κ` is the singular steady
state. `A_r` is the set of nonnegative functions in `L^{r+1} ∩ L^∞`, `r > r_c = max{N(p-m)/θ - 1, 0}`.
The solution with datum `u₀ ∈ A_r` is the monotone limit `sup_η u_η` of the regularised problems of
Assumption 2.1. Condition (5.1) is `p > p_** = m(N+2σ+2)/(N-2)` and `(N-2-2a)² ≥ 4θ(N-2-a)`.
It is satisfiable: by the paper it holds for all large `p` when `N > 10+4σ`, for example
`N=8, m=2, σ=-1, p=6`, where `a = 1/2`, `25 ≥ 22` and `p_** = 8/3`.

> **Conjecture 5.2.** Let `p` satisfy (5.1), and let `u₀ ∈ A_r` satisfy `u₀ ≤ S` and
> `|x|^α u₀(x) → A` as `|x| → ∞`. Then the solution is global and `|x|^α u(t,x) → A` as `t → ∞`, locally
> uniformly in `R^N \ {0}`.

## Counterexample

**Lemma 1.** Let `p > p_c`, `c > 0`, and `B_c(x) = A (c+|x|^θ)^{-1/(p-m)}`. Then on `R^N \ {0}`

    Δ(B_c^m) + |x|^σ B_c^p = - c a (a+θ) A^m |x|^σ (c+|x|^θ)^{-β-2} < 0,   β = m/(p-m) = a/θ = 1/(q-1),

and `B_c` is a bounded stationary weak supersolution on all of `R^N` (Definition 2.2 of the paper).

*Proof.* Let `r = |x|`, `R = c + r^θ`, `V = B_c^m = A^m R^{-β}`. Then `V' = -A^m a r^{θ-1} R^{-β-1}`. Since
`θ-2 = σ` and `βθ = a`,

    V'' + (N-1)/r V' = -A^m a [ (N+σ) r^σ R^{-β-1} - (a+θ) r^{σ+θ} R^{-β-2} ].

Also `B_c^p = V^q = A^m κ R^{-β-1}`, because `A^{m(q-1)} = κ` and `βq = β+1`. The sum equals
`A^m a r^σ R^{-β-2}` times

    -(N+σ)R + (a+θ) r^θ + (N-2-a)R = -(a+θ)R + (a+θ) r^θ = -(a+θ)c,

where `N+σ = N-2+θ` was used. This is the identity.

Near the origin `V` is bounded and continuous, `V ∈ C²(R^N\{0})`, and `|∇V| ≤ C r^{σ+1}`. Hence
`|∇V|² ≤ C r^{2σ+2}` is integrable near 0 (`2σ+2 > -2 > -N`), so `V ∈ H¹_loc(R^N)`. Integrate by parts for a
test function `φ ≥ 0` outside `B(0,ε)`. The boundary term is at most `C ε^{N-1} ε^{σ+1} = C ε^{N+σ} → 0`, so
no mass appears at 0 and `∫ (∇V·∇φ - |x|^σ B_c^p φ) ≥ 0`. ∎

**Theorem 2.** Let `N ≥ 3`, `m > 1`, `σ ∈ (-2,0)` and `p > p_c`; in particular `p` may be any exponent
satisfying (5.1). Let `u₀ = B_c`, `c > 0`. Then `u₀ ∈ A_r` for every `r > r_c`, `u₀ < S`, and
`|x|^α u₀ → A`. The solution is global, and for all `t ≥ 0` and a.e. `x`

    |x|^α u(t,x) ≤ A ( |x|^θ/(c+|x|^θ) )^{1/(p-m)} < A.

So `|x|^α u(t,x)` does not converge to `A` on any compact subset of `R^N\{0}` of positive measure, and
Conjecture 5.2 fails.

*Proof.* `B_c` is bounded and at most `A|x|^{-α}`, and `α(r+1) > N` for `r > r_c`; so `B_c ∈ A_r`. The
formula `|x|^α B_c = A(|x|^θ/(c+|x|^θ))^{1/(p-m)}` gives `B_c < S` and the limit `A`. The function `v = B_c` satisfies
the hypotheses of the paper's Lemma 2.4: (H1) it is bounded and a stationary weak supersolution; (H2),
second alternative, `v` is bounded on `B(0,1)`, `v^m ∈ H¹(B(0,1))`, and `v` is a supersolution on `R^N`;
(H3) `u₀ ≤ v`, with equality. Hence `u(t) ≤ B_c` on `[0,T_max)`. Then `‖u(t)‖_∞ ≤ A c^{-1/(p-m)}`, and
Assumption 2.1(A) gives `T_max = ∞`. On a compact `K ⊂ R^N\{0}` the right-hand side is at most
`A - δ_K` with `δ_K > 0`, for all `t`. ∎

For `N=8, m=2, σ=-1, p=6, c=1`: `u₀ = (11/4)^{1/4} (1+|x|)^{-1/4}`, and
`Δu₀² + |x|^{-1}u₀⁶ = -(3/4)A²|x|^{-1}(1+|x|)^{-5/2}`.

**What the argument rests on.** Lemma 2.4 is proved in the paper: comparison with the regularised problems
by Kato's inequality and Gronwall, with the chain rule of Otto. I read that proof and found no gap in the
bounded case used here. Otto's lemma and the well-posedness results quoted from reference [29] of the paper
were not re-proved.

## How large must the tail defect be?

**Proposition 3 (the global-existence half, for `p > p_c`).** Let `u₀ ∈ A_r`, `u₀ ≤ S`, and suppose that for some `k > 0`

    1 - u₀(x)/S(x) ≥ k min(1, |x|^{-θ})   for a.e. x.

Then `u₀ ≤ B_c` for some `c > 0`, so the solution is global and bounded and does not converge to `S`.

*Proof.* Choose `r₀ ∈ (0,1)` with `S(r₀) ≥ 2‖u₀‖_∞`. As `(1+z)^{-g} ≥ 1-gz`, we have
`B_c/S = (1+c|x|^{-θ})^{-1/(p-m)} ≥ 1 - c|x|^{-θ}/(p-m)`. For `|x| ≥ r₀` this is at least `1 - k min(1,|x|^{-θ})`
once `c ≤ k(p-m) r₀^θ`. For `|x| < r₀`, `B_c(x) ≥ B_c(r₀)`, and `B_c(r₀) → S(r₀)` as `c → 0`, so
`B_c(r₀) ≥ ‖u₀‖_∞` for small `c`. Then Lemma 2.4 applies as before. ∎

Corollary 1.3 of the paper needs `u₀ ≤ ϑS` with `ϑ < 1`; for `ϑ = 1` it needs (5.1) to fail. Proposition 3
allows the full tail amplitude `A` under (5.1).

Under (5.1), regular steady states give a sharper obstruction. Let `V_b` be the solution of
`V'' + (N-1)V'/r + r^σ V^q = 0`, `V(0) = b` (Lemma 2.7 of the paper), `u_b = V_b^{1/m}`,
`y(s) = e^{as}V_b(e^s)`, `Y = A^m`, `d = N-2-2a`, and let `0 < λ₁ ≤ λ₂` be the roots of `λ² - dλ + θ(N-2-a) = 0`,
which are real exactly because of (5.1). Note `θ(N-2-a) = (q-1)κ`.

**Proposition 4.** Under (5.1), `V_b` is positive on `[0,∞)`, `y` increases to `Y` without reaching it, and
`e^{λ₁s}(Y-y(s))` is positive and nondecreasing. So `u_b < S`, `|x|^α u_b → A`, and `u_b` is itself a stationary
counterexample. If the inequality in (5.1) is strict, then `Y - y(s) ≤ C e^{-λ₁s}` for all `s`.

*Proof.* `y'' + dy' = κy - y^q`. Put `w = Y - y`. By convexity of `y ↦ y^q`,
`h := y^q - Y^q - qκ(y-Y) ≥ 0`, with equality only at `y = Y`, and `w'' + dw' + λ₁λ₂w = h`.
Let `g = w' + λ₁w`. Then `g' + λ₂g = h ≥ 0`, so `e^{λ₂s}g` is nondecreasing. It tends to 0 as `s → -∞`
(there `w → Y`, `w' → 0`), so `g ≥ 0`; and `g > 0`, since `h > 0` near `-∞`. Hence `e^{λ₁s}w` is strictly
increasing with limit 0 at `-∞`, so `w > 0`. This holds on the whole interval of existence, equality in
(5.1) included. In the proof of Lemma 2.7, a first critical point of `y` can only occur at a level `≥ Y`, and
reaching the end of a finite interval with `y` increasing is impossible. So `y` is increasing on `R`, with limit `Y`.

Now let `λ₁ < λ₂`. Since `y' > 0`, `0 ≤ g ≤ λ₁w`; and `h ≤ Cw²` for `w ∈ [0,Y]`. Take `μ ∈ (λ₁/2, λ₁)`,
`K = 1/(λ₂-μ)` and `G = w + Kg`. Then `G' ≤ -(λ₁-KCw)w - Kμg`, which is `≤ -μG` once `KCw ≤ λ₁-μ`, that
is, for large `s`, because `w → 0`. So `w = O(e^{-μs})` and `h = O(e^{-2μs})`. From `g' + λ₂g = h` we get
`g = O(e^{-ρs})` for any `ρ ∈ (λ₁, min(λ₂,2μ))`. Hence `(e^{λ₁s}w)' = e^{λ₁s}g` is integrable at `+∞`, and
`e^{λ₁s}w` is bounded. ∎

**Corollary 5.** Let (5.1) hold with strict inequality, let `u₀ ∈ A_r`, `u₀ ≤ S`, and suppose
`1 - (u₀/S)^m ≥ k min(1,|x|^{-λ₁})` for some `k > 0`. Then `u₀ ≤ u_b` for some `b`; the solution is global and
bounded, and does not converge to `S`.

*Proof.* Every `V_b` is a translate: `V_b(r) = r^{-a}y(log r + τ)` with `y` fixed and `τ → ∞` as `b → ∞`.
So `1 - (u_b/S)^m ≤ (C/Y) e^{-λ₁τ} |x|^{-λ₁}`. Conclude as in Proposition 3, using that `V_b` is decreasing;
Lemma 2.4 applies to `u_b`, a bounded steady state. ∎

Here `θ < λ₁`: the polynomial `λ² - dλ + θ(N-2-a)` equals `θ(θ+a) > 0` at `θ`, and `θ ≥ λ₂` is impossible because
`λ₁λ₂ = θ(N-2-a)` with `λ₁ ≤ d < N-2-a`, which forces `λ₂ > θ`. So Corollary 5 covers more data than Proposition 3.

**What a corrected conjecture must exclude.** Convergence to `S` fails for every `u₀` lying below some `u_b`.
A tail hypothesis has to force `(S^m - u₀^m)|x|^{a+λ₁}` to be small at infinity in some sense. Whether
`S^m - u₀^m = o(|x|^{-a-λ₁})`, with `u₀ ≤ S`, is enough for `u(t) → S` is **not** proved here. Nor is global existence for
all `u₀ ≤ S` in `A_r` proved (for instance when `u₀ = S` outside a ball).

## Verification

* `check_barrier.py`: the identity of Lemma 1 symbolically (sympy returns 0), and numerically at 40 digits
  for 300 random parameter sets with `p > p_c` at four radii (largest relative error 2.6e-36).
* `check_steady.py`: Proposition 4 for 25 random parameter sets with (5.1): `w > 0`, `y' > 0`,
  `e^{λ₁s}w` nondecreasing, and `θ < λ₁`. These are floating-point checks, not proofs.
* `draft.lean` compiles with **one `sorry`**. It contains the conjecture, with the solution defined as the
  supremum of weak solutions of the regularised problems, and the disproof for `N=8, m=2, σ=-1, p=6`.
  Proved there: (5.1), `u₀ ∈ A_r`, `u₀ ≤ S`, the limit at infinity, the radial identity, and the deduction of
  `¬ Statement` from the comparison lemma. The `sorry` is that comparison lemma (Lemma 2.4 for this barrier).
  So the disproof is **not** Lean-verified.

## Prior art

Searches of 25 December 2026: the arXiv number in GitHub issues and repositories, in public trackers and in a
local copy of recent arXiv papers gave nothing. Two web searches (title, authors, content) returned only the paper itself. The GitHub
searches by content mostly failed on rate limits. Zenodo, the Palomar registry and Semantic Scholar (citations)
could not be reached. The project's earlier scouting note had already proposed regular steady states as
a counterexample, on numerical evidence; the explicit barrier and the proofs above are new to this file. I did not
check whether the barrier `B_c` appears elsewhere in the literature.

## References

1. R. Ben Belgacem, M. Majdoub, arXiv:2611.06318v2: Assumption 2.1, Definition 2.2, Lemmas 2.4 and 2.7,
   Corollary 1.3, Section 5.
2. Reference [29] of that paper (well-posedness) and Otto's chain rule, reference [58]; both used only through it.

## Lean status (second pass, 25 December 2026)

`draft.lean` was recompiled with the checker's toolchain: it compiles, with the single `sorry` in
`comparison` (line 195). The formal `Statement` was compared again with the paper (Assumption 2.1,
problem (R_η), condition (5.1), Conjecture 5.2): quantifiers, ranges and the definition of the solution as
the monotone limit of the regularised problems agree. The remaining gap is a comparison principle for
every weak solution of (R_η) in the formal class against the explicit barrier, i.e. Lemma 2.4 of the paper
for this barrier. Its proof needs Steklov averaging in time, extension of the weak formulation to H¹
test functions by mollification, and the chain rule for Lipschitz functions of H¹ functions (Kato's
inequality). Mathlib has no weak derivatives or Sobolev spaces, so this was not attempted. The disproof is
therefore still **not** Lean-verified; the mathematical argument above is unchanged.
