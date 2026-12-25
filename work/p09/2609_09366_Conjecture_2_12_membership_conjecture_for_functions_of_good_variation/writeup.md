# arXiv:2609.09366, Conjecture 2.12 (membership conjecture for functions of good variation)

**Source.** *Regular Arithmetic Functions, Volume I. Theory, Applications, Examples*, arXiv:2609.09366 (v2), §2.2, Definitions 2.4 and 2.5, Example 2.11, Conjecture 2.12.

## Definitions (as in the paper)

A *recurrence-admissible profile* is a function g : (0,1] → ℝ that is finite at every point and has g(1) ≠ 0. For real β the coefficients a_n are fixed by

  Σ_{k=1}^n a_k g(k/n) = n^{-β}  (n ≥ 1),

and A(n) = Σ_{k≤n} a_k. The exponent β is *transparent* if A(n) = Ξ n^{-β} + o(n^{-β}) for some constant Ξ.

- The threshold is τ(g) = sup{a : every β < a is transparent}.
- g is a *function of good variation* (FGV) if τ(g) is finite and A(n) = O(n^{-τ(g)+ε}) for every β ≥ τ(g) and every ε > 0.

**Conjecture 2.12.** Let g : (0,1] → (0,∞) be a nonconstant recurrence-admissible profile. Assume either (i) g is bounded and Riemann integrable on (0,1], or (ii) g is Riemann integrable on [δ,1] for every δ > 0 and u ↦ g(1/u) is slowly varying at infinity. Then g is an FGV.

## Verdict: false as printed (claimed_disproof)

**Counterexample.** Put g(x) = 1 for 0 < x < 1 and g(1) = 2. Any d > 1/2 with d ≠ 1 works in place of 2; we use d = 2.

**Hypotheses.** The profile is positive and finite, and g(1) = 2 ≠ 0. It is nonconstant, since g(1/2) = 1 ≠ 2 = g(1). It is bounded by 2. It is Riemann integrable on (0,1], because its only discontinuity is at x = 1. So branch (i) applies.

**Recurrence.** For n ≥ 1 we have k/n < 1 when k < n, so the defining equation reads A(n−1) + 2a_n = n^{-β}. This gives

  A(n) = (A(n−1) + n^{-β})/2,  A(0) = 0.

**Every β is transparent, with Ξ = 1.** Put w(n) = n^{-β}, B(n) = A(n)/w(n) and r_n = w(n)/w(n+1) = (n/(n+1))^{-β}. Then r_n → 1, and for n ≥ 1

  B(n+1) − 1 = (r_n (B(n) − 1) + (r_n − 1))/2,

so |B(n+1) − 1| ≤ (|r_n|/2)|B(n) − 1| + |r_n − 1|/2.

**Contraction lemma.** Suppose |z_{n+1}| ≤ c_n|z_n| + e_n eventually, with c_n → 1/2 and e_n → 0. Then z_n → 0.

Proof. Fix ε > 0. Eventually c_n ≤ 3/4 and e_n ≤ ε/8. Then u_n = |z_n| − ε/2 satisfies u_{n+1} ≤ (3/4)u_n. So u_{N+k} ≤ (3/4)^k max(u_N, 0), which tends to 0. Hence |z_n| < ε eventually.

So B(n) → 1. That is, A(n) = n^{-β} + o(n^{-β}) for every real β.

**Conclusion.** Every β is transparent, so τ(g) = +∞. Then τ(g) is not finite and g is not an FGV, although it satisfies every hypothesis of Conjecture 2.12. For general d > 1/2 the same argument works with ρ = (d−1)/d, |ρ| < 1, and A(n) = d^{-1} Σ_j ρ^{n−j} j^{-β}.

**Numerical check.** `raf_check.py` solves the defining equation directly for d ∈ {2, 0.75, 5} and β ∈ {−3, …, 7}. In every case n^β A(n) → 1.

## Lean

`solution.lean` proves `theorem solution : ¬ Statement`. The checker accepted it (PASS, id `own_arXiv_2609_09366_Conjecture_2_12_03959773`), using only the standard axioms.

How the paper's notions are modelled:
- **Coefficients.** The a_n are defined by the triangular recursion of (2.2), with a_0 = 0.
- **Transparency.** Little-o with respect to `atTop` on ℕ.
- **Threshold.** τ is a `sSup` in `EReal`.
- **Riemann integrability.** Mathlib's `BoxIntegral.Integrable` with `IntegrationParams.Riemann` on the box (a,b] ⊂ ℝ¹; its tags lie in [a,b].
- **Slow variation.** Karamata's definition: L(cu)/L(u) → 1 for every c > 0.

Proving branch (i) for the counterexample uses Mathlib's `integrable_of_bounded_and_ae_continuousWithinAt`.

## Caveat (how to read the verdict)

The counterexample is equal almost everywhere to a constant. The paper excludes constant profiles because they have τ = +∞. This profile has the same degeneracy, but it is not excluded by the word "nonconstant". The author takes values on a null set seriously: Example 2.11, the diagonal profile, differs from 0 only at x = 1. So the counterexample lies in the literal scope of the statement.

Still, the author probably meant "not a.e. constant". That reading is false too: see the next section.

## Second counterexample: the statement stays false for profiles that are not a.e. constant

Added after the review; the argument is the proof reviewer's (part B of `review_proof.json`), checked again and formalized.

Put h(x) = 1 + x for 0 < x < 1 and h(1) = 1/4. It is positive, bounded by 2, Riemann integrable and not a.e. constant,
so branch (i) applies. Fix β ≥ 1, let f_n = n^{1−β} ∈ (0,1] and S(n) = Σ_{k≤n} k a_k. The defining equation times n reads
n A(n−1) + S(n−1) + (n/4) a_n = f_n. Subtracting it from the equation at n+1 gives

  ((n+1)/4) a_{n+1} = f_{n+1} − f_n − A(n−1) − (7n/4 + 1) a_n.

By induction |a_n| ≥ 4^n and |A(n−1)| ≤ |a_n|/2: a_1 = 4 and A(0) = 0, and since |f_{n+1} − f_n| ≤ 1 ≤ |a_n|/4 the
right side is at least (7n+1)/4 · |a_n| in absolute value, so |a_{n+1}| ≥ 4|a_n| and |A(n)| ≤ (3/2)|a_n| ≤ |a_{n+1}|/2.
Hence |A(n)| ≥ |a_n|/2 ≥ 4^n/2 for every β ≥ 1. If h were of good variation with finite threshold t, then β = max(t,1)
and ε = 1 would give A(n) = O(n^{1−t}), a contradiction.

`solution_not_ae_constant.lean` proves this: its `Statement` is Conjecture 2.12 with "nonconstant" replaced by "not
almost everywhere constant on (0,1]". The checker accepted it (PASS, id
`own_arXiv_2609_09366_Conjecture_2_12_nonco_c425f990`).

**What is not settled.** Both counterexamples have a jump at x = 1, where the recurrence reads its diagonal value g(1).
Nothing here says anything about profiles continuous at 1 (for instance continuous profiles).

## Prior art

- `prior.py` found nothing relevant; its GitHub searches were rate-limited and Zenodo and Semantic Scholar were blocked.
- A web search found only the paper itself and secondary summaries, which call the conjecture open.
- I could not open arxiv.org pages directly. I read the paper through the local bulk copy.

## Prior art, repeated 25 December 2026 with the repaired lookup

GitHub issues and pull requests that name arXiv:2609.09366: seven, all about OEIS sequences, none about this conjecture.
Two further web searches and a text search in local copies of several public collections of AI-assisted solutions found no
earlier proof or disproof. NOT searched: Zenodo, the Palomar registry, Semantic Scholar (blocked on this machine).
An extract of the paper says that membership is proved there (Chapter 6) for a class of positive absolutely continuous
profiles. Both counterexamples jump at x = 1, so there is no conflict.
