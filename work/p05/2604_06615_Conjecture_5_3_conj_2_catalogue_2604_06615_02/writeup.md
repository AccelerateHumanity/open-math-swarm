# Conjecture 5.3 of arXiv:2604.06615 is false

**Source.** *Newton polytopes of immanants of some combinatorial matrices*, arXiv:2604.06615v2, Conjecture 5.3.

**Statement.** For a skew partition λ/μ with n rows and d boxes let
F_{λ/μ}(x,y) = Σ_{ν⊢n} s_ν(y) Imm_ν H(λ,μ)(x) = Σ_{θ⊢d} E^θ_{λ/μ}(y) s_θ(x), with H(λ,μ) = (h_{(λ_i−i)−(μ_j−j)}).
For f = Σ c_α y^α put N(f) = Σ c_α y^α/α!. *Conjecture 5.3: if λ/μ is a border strip and θ ⊢ d, then N(E^θ_{λ/μ}) is Lorentzian.*

Convention on variables: the paper says (Section 1) that symmetric functions are viewed as symmetric polynomials "by
restricting in finitely many variables" and usually omits the variables; Conjecture 5.3 names no number of variables. We
read it as "in every finite number N of variables".

**Verdict.** False. For every border strip λ/μ with n ≥ 5 rows and θ = (d), N(E^θ) is not Lorentzian in N variables
as soon as

  N − 1 > (n² + n − 4) / (2(n − 4)).                                                                (*)

The least such N is 15, 11, 10, 10, 10, 10, 11, 11 for n = 5, …, 12. If the number of variables is taken to be n (the
degree of E^θ), condition (*) holds for every n ≥ 10, so the conjecture also fails under that reading.
The smallest instance, λ = (1,1,1,1,1), μ = ∅, θ = (5), N = 15, is formalized in Lean (`solution.lean`).

## Proof

**Step 1: E^{(d)} = Σ_{α composition of n} p_α.** Put x = (1,0,0,…). Then s_θ(x) = 0 for θ ≠ (d) and s_{(d)}(x) = 1, so
E^{(d)}(y) = F(x=(1,0,…), y). There h_k = 1 for k ≥ 0 and 0 for k < 0. A border strip satisfies μ_i < λ_i and
λ_{i+1} = μ_i + 1, so the entry (i,j) of H becomes 1 when j ≥ i − 1 and 0 when j ≤ i − 2:
* j ≥ i: λ_i − μ_j + j − i ≥ λ_i − μ_i > 0;
* j = i − 1: λ_i − μ_{i−1} − 1 = 0;
* j ≤ i − 2: λ_i − μ_j + j − i ≤ λ_i − μ_{i−1} + j − i = 1 + j − i < 0.

By Frobenius' formula Σ_ν χ^ν(π) s_ν = p_{cyc(π)}, hence E^{(d)} = Σ p_{cyc(π)} over the permutations π of [n] with
π(i) ≥ i − 1 for all i. These are the products of the cycles (a+m → a+m−1 → … → a+1 → a+m) on the consecutive blocks of
a composition α of n, one for each α, with cycle type α. (This is the case θ = (d) of Proposition 3.2 of the paper,
where all Kostka numbers are 1.)

**Step 2: four coefficients.** With u_i = Σ_{k≥1} y_i^k we have Σ_α p_α = Σ_{m≥1}(Σ_i u_i)^m, i.e. the degree n part of
1/(1 − Σ u_i). Let g = 1/(1−u_1) = 1 + y/(1−2y), y = y_1. The coefficients of y_2^0, y_2, y_2², y_2y_3 in 1/(1−u_1−u_2−u_3) are
g, g², g² + g³, 2g³, and
[y^m] g² = 2^{m−2}(m+3), [y^m] g³ = 2^{m−4}(m+2)(m+7) for m ≥ 1. So, for n ≥ 3, writing c(a,b,…) for the coefficient of
y_1^a y_2^b ⋯ in E^{(d)},

* A = c(n) = 2^{n−1},
* B = c(n−1,1) = 2^{n−3}(n+2),
* C = c(n−2,2) = 2^{n−6}(n²+9n+4),
* D = c(n−2,1,1) = 2^{n−5} n(n+5).

**Step 3: the quadratic form.** ∂^β N(f) = Σ_α c_{α+β} y^α/α!, so the matrix of second derivatives of
∂_1^{n−2} N(E^{(d)}) is Q_11 = A, Q_1j = B, Q_jj = C, Q_jk = D (j ≠ k in {2,…,N}). Let M = N − 1. On the plane
spanned by e_1 and w = e_2 + … + e_N it is

  q(a e_1 + b w) = A a² + 2MB ab + M(C + (M−1)D) b².

Here A > 0, and q is positive definite on this plane if and only if A(C + (M−1)D) > M B². Dividing by 2^{2n−7},

  n² + 9n + 4 + 2(M−1)n(n+5) − 2M(n+2)² = 2M(n−4) − (n² + n − 4),

which is positive exactly when (*) holds (n ≥ 5). A symmetric matrix that is positive definite on a plane has at least two
positive eigenvalues, so N(E^{(d)}) is not Lorentzian. For M = n − 1 the condition reads n² − 11n + 12 > 0, true for all
n ≥ 10. ∎

**The smallest case.** n = 5: A, B, C, D = 16, 28, 37, 50. For N = 15,
q = 16a² + 784ab + 9618b² = 16(a + 49b/2)² + 14b² > 0.

## Verification

* `verify.py` recomputes E^{(5)} for the column (1^5) from the definition (characters, Kostka numbers, immanants), compares
  it with Σ p_α, checks the formulas for A, B, C, D for 3 ≤ n ≤ 10, and prints the exact thresholds.
* `solution.lean` (accepted by the checker, id own_arXiv_2604_06615_Conjecture_5_3_1a6d5b79; axioms propext, Classical.choice, Quot.sound) proves `¬ Statement`. Definitions: Schur polynomials through Kostka numbers and monomial symmetric
  polynomials (equation (2.2) of the paper), irreducible characters as traces on the Specht modules ℝ[S_n]c_ν
  (Fulton–Harris, Theorem 4.3), E^θ through the expansion (1.3), Lorentzian through eigenvalues as in Section 5 of the paper.
  The existence of the expansion (1.3) for the example is proved there too, so the refutation is not vacuous.

## What remains uncertain or open

* The paper reports a check of all border strips with at most 10 boxes, without giving the number of variables. The example
  (1^10), θ = (10) already fails in 10 variables, and columns with 5 to 9 boxes fail in more variables. We do not know which
  number of variables was used in that check.
* The bound (*) concerns the derivative ∂_1^{n−2} only. Whether the conjecture holds for a small fixed number of variables
  (for instance N ≤ 9), or for border strips with at most 4 rows, is not settled here.
* Prior art: no earlier solution was found through our trackers, GitHub search (one of the queries was rate-limited) and web search.
  Zenodo, Semantic Scholar and the Palomar registry could not be opened.

## References

* arXiv:2604.06615v2.
* P. Brändén, J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), 821–891 (cited through the paper).
* W. Fulton, J. Harris, *Representation Theory*, Theorem 4.3 (standard fact, quoted from memory).
