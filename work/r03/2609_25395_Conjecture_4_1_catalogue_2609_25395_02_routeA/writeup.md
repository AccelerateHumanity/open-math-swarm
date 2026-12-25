# Conjecture 4.1 of arXiv:2609.25395 is false for infinite Coxeter groups

**Source.** Ming Yean Lim, *On inversion sets of joins in weak Bruhat order*, arXiv:2609.25395v1, Conjecture 4.1:
"For any A ⊆ T, we have br(A) ⊆ cl(A)", with br the Bruhat preclosure and cl Dyer's 2-closure. In Sections 3 (opening)
and 3.1, where these are defined, W is an arbitrary Coxeter group; finiteness is imposed only in Section 3.2.

**Verdict.** Disproved as stated, by an explicit example in an infinite group of rank 3. The example says nothing about
finite W, the case the paper applies the conjecture to (Conjecture 4.2, types A, D, E). That case is not settled here;
a partial result is given below.

## The counterexample

W = <a, b, c | a² = b² = c² = (ac)² = 1> = (C2 × C2) * C2, with simple roots α, β, γ and
(α,α) = (β,β) = (γ,γ) = 1, (α,β) = (β,γ) = -1, (α,γ) = 0. Write (x,y,z) for xα + yβ + zγ, put d = ac and g = dbdb, and

| reflection | root |
|---|---|
| t1 = c | (0,0,1) |
| t2 = a | (1,0,0) |
| t3 = dbd | (2,1,2) |
| t4 = g c g⁻¹ | (20,12,21) |
| t5 = g a g⁻¹ | (21,12,20) |

Let A be the set of these five.

**1. The reflection t = dbdbdbd = (dbd) b (dbd)⁻¹, with root (12,7,12), lies in br(A).** The partial products are

c, ca = d, d·dbd = bd, bd·gcg⁻¹ = dbcbdbd, bd·g(ca)g⁻¹ = bd·dbdb·d·bdbd = dbdbdbd.

These are normal forms in the free product (C2 × C2) * C2, with ℓ(d) = 2, so their lengths are 1 < 2 < 3 < 10 < 11.

**2. A is 2-closed.** The action is integral, so every root is an integer vector of norm
N(x,y,z) = x² + y² + z² - 2xy - 2yz = 1. Let u ≠ v be in A, and let pu + qv be a root with p, q ≥ 0.
Put k = 2(u,v). Then p² + q² + kpq = 1. Let D be the gcd of the 2×2 minors of (u,v); then m = Dp and n = Dq are
integers, and m² + n² + kmn = D². The values are

| pair | k | D |
|---|---|---|
| t1,t2 | 0 | 1 |
| t1,t3 and t2,t3 | 2 | 1 |
| t2,t4 and t1,t5 | 16 | 3 |
| t1,t4 and t2,t5 | 18 | 4 |
| t3,t4 and t3,t5 | 10 | 1 |
| t4,t5 | 0 | 1 |

In every row D² < k + 2. If m, n ≥ 1, the left side is at least 2 + k > D², a contradiction. So m = 0 or n = 0, and the
root is u or v. For u = v, the only positive root on the ray is u itself.

Hence cl(A) = A. The root (12,7,12) is not in A, so t is in br(A) but not in cl(A). ∎

**Checks.** `solution.lean` proves `¬ Statement` and was accepted by the project's Lean checker
(id own_arXiv_2609_25395_Conjecture_4_1_9ea4ee39; axioms propext, Classical.choice, Quot.sound). `verify.py` rechecks
the word computation, and rechecks closedness by brute force over the roots of depth at most 14.

**About the Lean statement.** `RootRefl cs α t` ("t = s_α") is a relation: there are w and i with α = wα_i and
t = w s_i w⁻¹. That this relation is a bijection between Φ⁺ and T is a standard fact, not proved in the file.
Finite rank is assumed in `Statement`, which only makes the disproof stronger.

**How it was found.** For a fixed root, `sat_search.py` asks a SAT solver for a set of labels, closed within the label
pool, that has an increasing path to the reflection. `five.py` enumerates 5-step paths. Candidates also appeared for the
Coxeter graphs with (m12, m23, m13) = (∞,3,2) and (3,3,∞). Within the limited ranges run, none appeared for affine A2,
affine A3 or the universal group of rank 3.

## Partial result in the finite case

**Proposition.** Let W be finite and simply-laced, and let A ⊆ Φ⁺ be 2-closed. If β ∈ br(A) has some simple-root
coefficient equal to 1, then β ∈ A.

*Proof.* Normalize (α,α) = 2. Let f(v) be the coefficient of α_i in v, with f(β) = 1. Let s_β = t_1…t_m be the increasing
product with t_r = s_{α_r}, and put u_r = t_1…t_r and γ_r = u_{r-1}α_r. The length condition says γ_r > 0. From
f(u_r v) = f(u_{r-1} v) - (v,α_r) f(γ_r), summing over r gives f(v) - f(s_β v) = Σ f(γ_r)(v,α_r). The left side is
(v,β)f(β) = (v,β). The form is nondegenerate, so β = Σ f(γ_r)α_r, with nonnegative integer coefficients.
So β is a sum of n elements of A, repetitions allowed. Take n minimal. If n ≥ 2, comparing norms gives
Σ_{i<j}(δ_i,δ_j) = 1 - n < 0 for the summands δ_i, so some pair has negative product. That product is -1, since positive
roots are not opposite. The sum of that pair is then a root, and it lies in A because A is 2-closed. This contradicts the
minimality of n. ∎

For arbitrary A, apply the proposition to cl(A), using br(A) ⊆ br(cl(A)). Every positive root of types A and D has a
coefficient 1, by the usual lists. `verify.py` finds the same for E6 and E7, and finds that in E8 the highest root is the
only exception. So br(A) ⊆ cl(A) holds in types A, D, E6 and E7, and in E8 for every root except possibly the highest one.
This part has not been formalized in Lean. The E8 highest root and the finite types that are not simply-laced are not
treated here.

## Prior art

The project lookup (GitHub and public trackers) and two web searches found no earlier proof or counterexample. Zenodo,
Semantic Scholar and the Palomar registry could not be reached, and one GitHub query was rate limited.
I searched the text of arXiv:2512.08711 and arXiv:2609.27253 for the word "conjecture" and read those passages, not the
whole papers. Example 1.4 of arXiv:2609.27253 concerns a different failure in affine A2: there br of a union of two
inversion sets is not biclosed.

## References

- M. Y. Lim, arXiv:2609.25395.
- A. Dermenjian, *Bruhat preclosure*, arXiv:2512.08711.
- *Bounded joins of biclosed sets*, arXiv:2609.27253.
- M. Dyer, *On the weak order of Coxeter groups*, Canad. J. Math. 71 (2019), 299–336.
