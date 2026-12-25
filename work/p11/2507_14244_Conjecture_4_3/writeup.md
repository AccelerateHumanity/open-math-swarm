# Conjecture 4.3 of Bényi and Ćurgus is true

**Source.** Á. Bényi, B. Ćurgus, *Floor, ceiling and the space between*, arXiv:2507.14244v3, Conjecture 4.3.

**Statement.** For α > 0 let f_α(n) = ⌊α²n⌋ − ⌊α⌊αn⌋⌋, n ∈ N = {1, 2, …}. For every positive irrational α,
{1, …, ⌊α⌋} ⊆ Range(f_α).

**Verdict.** Proved, uniformly in α (no case distinction on rational relations between 1, α, α²), and
formalized in Lean (`solution.lean`).

## Proof

Write {x} for the fractional part. Since α⌊αn⌋ = α²n − α{αn}, for every integer k

(1) f_α(n) ≤ k ⇔ α{αn} − {α²n} ≤ k,

that is, f_α(n) = ⌈α{αn} − {α²n}⌉. If α < 1 there is nothing to prove. Let α > 1 and 1 ≤ k ≤ ⌊α⌋;
α is irrational, so k < α. Suppose that f_α(n) ≠ k for all n ≥ 1.

**Step 1. For every ε > 0 there are n ≥ 1 and integers p, q with |αn − p − k/α| < ε and |α²n − q| < ε.**

Let η = min(ε/3, 1/(2(α+1))).

*A small step.* There are n₀ ≥ 1 and integers p, q with 0 < d₁ := αn₀ − p < η and |d₂| < η, d₂ := α²n₀ − q.
By the pigeonhole principle some n₁ gives errors (d₁, d₂) of size < min(ε', 1)/2 for any wanted ε' > 0, and
d₁ ≠ 0. If d₁ < 0, use pigeonhole again to get M ≥ 1 with M(d₁, d₂) within
min(min(ε',1)/2, |d₁|) of an integer point (r, s) in both coordinates. M = 1 is impossible: r would be an
integer with 2d₁ < r < 0, while 2d₁ > −1. So M ≥ 2, and (M−1)n₁ has errors (Md₁ − r) − d₁ > 0 and
(Md₂ − s) − d₂, both of size < ε'.

*The walk.* Put v_j = {αjn₀}, u_j = {α²jn₀}, g_j = αv_j − u_j.

- Start: v₁ = d₁, so g₁ ≤ αη < 1 ≤ k. So f_α(n₀) ≤ k, hence ≤ k − 1.
- End: αn₀ is irrational and k/α < 1, so v_J > k/α for some J ≥ 1. Then g_J > k − 1, so f_α(Jn₀) ≥ k.

Hence there is j ≥ 1 with f_α(jn₀) ≤ k − 1 and f_α((j+1)n₀) > k − 1, thus > k since k is missed. By (1),
g_j ≤ k − 1 and g_{j+1} > k.

*The jump.* Write v_{j+1} = v_j + d₁ − w₁ and u_{j+1} = u_j + d₂ − w₂ with integers w₁, w₂. As v, u ∈ [0,1) and
d₁ > 0, |d₂| < 1, we have w₁ ≥ 0 and w₂ ≤ 1. The increment is αd₁ − d₂ − αw₁ + w₂ > 1, where
αd₁ − d₂ < (α+1)η ≤ 1/2. If w₁ ≥ 1 the increment is < 1/2 − α + 1 < 1; if w₂ ≤ 0 it is < 1/2. So w₁ = 0 and
w₂ = 1. Then 0 ≤ u_{j+1} = u_j + d₂ − 1 < η, and, using αv_j ≤ k − 1 + u_j < k,
k < αv_{j+1} = αv_j + αd₁ < k + αη. So 0 < v_{j+1} − k/α < η. This is Step 1 with n = (j+1)n₀.

**Step 2. This is impossible.** Let u = {α²}.

*If u = 0*, α² is an integer and {α²n} = 0 for all n. Choose n ≥ 1 with (k−1)/α < {αn} < k/α < 1 (α is
irrational). Then k − 1 < α{αn} − {α²n} < k and f_α(n) = k, a contradiction.

*If 0 < u < 1*, then (k−1+u)/α < min(1, (k+u)/α), because k < α. The number k/α is irrational, so there are j ≥ 1
and an integer m such that x := α + jk/α − m lies strictly between these bounds. So 0 < x < 1 and
k − 1 < αx − u < k. These are finitely many strict inequalities; keep j and m fixed, and take n, p, q from Step 1
with ε small. For N = 1 + jn,

αN − (jp + m) = x + j(αn − p − k/α),  α²N − (⌊α²⌋ + jq) = u + j(α²n − q).

For ε small enough the right-hand sides are in (0,1), so they are {αN} and {α²N}, and
k − 1 < α{αN} − {α²N} < k. So f_α(N) = k, a contradiction. ∎

## Consequences in the paper

By the authors' Proposition 4.4 the range of f_α, for irrational α > 0, is one of {1..⌊α⌋}, {0..⌊α⌋}, {1..⌈α⌉},
{0..⌈α⌉}; and the inclusion of their Proposition 4.2 is an equality. For α < 1 Conjecture 4.3 is empty, and this
argument does not address their Conjecture 4.5.

## Checks

- `solution.lean`: complete Lean 4 / Mathlib proof of the statement above.
- `check.py`: exact integer arithmetic over 19632 parameter triples for α = (r + √d)/b, with d < 60, b ≤ 12,
  |r| ≤ 40 and 1 < α < 9. All values 1..⌊α⌋ occur; the largest least n needed is 228 (α = (16 + √57)/4, k = 2).

## Prior art

Web searches (title, authors, content) found no earlier proof. A 2026 paper in the same journal
(DOI 10.2478/awutm-2026-0006, seen only as a search extract) treats rational parameters. GitHub issue search was
mostly rate-limited, and Zenodo, Semantic Scholar and the Palomar registry could not be opened from this machine.

## References

- Á. Bényi, B. Ćurgus, *Floor, ceiling and the space between*, arXiv:2507.14244; DOI 10.2478/awutm-2025-0010.
