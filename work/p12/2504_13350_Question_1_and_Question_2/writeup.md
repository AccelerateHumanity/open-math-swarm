# Cesàro and de la Vallée-Poussin quasi-greedy bases are quasi-greedy

**Source.** M. Berasategui, P. M. Berná, S. J. Dilworth, D. Kutzarova, *Summability methods for the greedy
algorithm in Banach spaces*, arXiv:2504.13350v2, Section 7, Questions 1 and 2.

**Verdict.** Both questions have the answer **yes**. Statement and proof are checked in Lean 4 with Mathlib:
`solution.lean`, checker id `own_arXiv_2504_13350_Question_1_and_Questi_67986a7c`
(axioms: propext, Classical.choice, Quot.sound).

## Statement

Let X be a real or complex Banach space, (x_n) a sequence with dense span and biorthogonal functionals x_n*,
with sup‖x_n‖, sup‖x_n*‖ < ∞. Let (k_j) be a greedy ordering of x, C_n(x) = Σ_{j≤n} ((n+1−j)/n) x*_{k_j}(x) x_{k_j},
and V_n(x) = 2C_{2n}(x) − C_n(x).

**Theorem.** If ‖V_n(x)‖ ≤ K‖x‖ for all x, n ≥ 1 and all greedy orderings (VPQG), then the basis is C-quasi-greedy
with C depending only on K and α = sup‖x_n‖·sup‖x_n*‖.

If the basis is K-CQG, it is 3K-VPQG, so it is quasi-greedy too; this includes K = 1 (Question 2).

*Difference from the working brief:* the brief thought a counterexample to Question 1 plausible. It does not exist.
As in Definition 2.2 of the paper, quasi-greedy is stated below with greedy sets; every finite greedy set begins
some greedy ordering, so this is the same as the formulation with orderings.

## Conventions

x*_i(x) is the i-th coefficient of x. Coefficients tend to 0 (dense span, bounded functionals), so every finite
sequence of distinct indices whose initial segments are greedy sets extends to a greedy ordering. V_n(x) has weight 1 at the
places j ≤ n, weight (2n+1−j)/n ∈ (0,1] at n < j ≤ 2n, and 0 afterwards.

Hence:

**(H)** Let P, Q be disjoint with |P| = |Q| = n ≥ 1, coefficients of y of modulus ≥ τ on P, = τ on Q, ≤ τ outside P. For any
enumeration q_1,…,q_n of Q,
‖Σ_P x*_i(y)x_i + Σ_{j≤n} ((n+1−j)/n) x*_{q_j}(y) x_{q_j}‖ ≤ K‖y‖.

**(Q)** If all partial sums satisfy ‖Σ_{i∈B} v_i‖ ≤ M for B ⊂ A, then ‖Σ_A c_i v_i‖ ≤ 4M whenever |c_i| ≤ 1
(apply a norming functional g and split Re g(v_i), Im g(v_i) by sign).

## Step 1. Flat top parts

*If all coefficients of y have modulus ≤ τ, with equality on the finite set A, then ‖P_A y‖ ≤ Q₀‖y‖, Q₀ = 2K+α.*

If |A| = 2n, split A = P ∪ Q in halves. Use (H) for (P,Q) with an enumeration of Q and with the reversed one, and the same
with P, Q exchanged. The four vectors add up to (3+1/n) P_A y. So ‖P_A y‖ ≤ (4/3)K‖y‖. If |A| is odd, remove one element,
at cost α‖y‖.

## Step 2. Near unconditionality

*For every s ∈ (0,1] there is N(s), depending on s, K, α, such that: if all coefficients of z have modulus ≤ S, B is finite with
|x*_i(z)| ≥ sS on B, and |c_i| ≤ S, then ‖Σ_B c_i x_i‖ ≤ N(s)‖z‖.*

(This is in the paper for VPQG bases, via earlier work; here is a direct proof.) Put Q₁ = 2K+α+1, η = 1/(8Q₁).

*Top layer.* Let A be finite with |x*_i(z)| ≥ (1−η)S on A, let ε_i be the sign of x*_i(z), v_i = Sε_i x_i,
M = max_{B⊂A} ‖Σ_B v_i‖, attained at B₀. Change the coefficients of z on B₀ to Sε_i; call the result y.
By (Q), ‖y−z‖ ≤ 4ηM. By Step 1, M ≤ Q₁(‖z‖+4ηM) = Q₁‖z‖ + M/2, so M ≤ 2Q₁‖z‖, and by (Q) the claim holds on A with
constant 8Q₁.

*Iteration.* Let ρ = 1−η and A = {i : |x*_i(z)| ≥ ρS}, a finite set. Then z' = z − P_A z has norm ≤ (1+8Q₁)‖z‖ and
coefficients ≤ ρS. Induction on n gives the claim for s = ρⁿ, with N_{n+1} = 8Q₁ + N_n(1+8Q₁)/ρ.

## Step 3. Truncation quasi-greediness

*There is T = T(K,α) such that, if (k_j) is a greedy ordering of x, m ≥ 1, t = |x*_{k_m}(x)| and |c_j| ≤ t, then
‖Σ_{j≤m} c_j x_{k_j}‖ ≤ T‖x‖.*

Put N₂ = N(1/2), R = 8(N₂+1)(1+K), N₃ = N(1/R), T = 4(α + N₂(1+K)² + N₃(1+K)). Induct on m; let t > 0. (If the bound holds with
t = |x*_{k_m}(x)|, it holds for smaller t.) Write a_j = |x*_{k_j}(x)|. Let p < m be the number of j with a_j > 2t, and let
n = ⌈p/2⌉, so p ≤ 2n ≤ p+1 ≤ m.

* *Places j ≤ p.* The induction hypothesis for p at height 2t gives a bound (T/2)‖x‖.
* *Place p+1, if 2n = p+1.* At most α‖x‖.
* *Places 2n < j ≤ m.* Here t ≤ a_j ≤ 2t.
  * n = 0: all coefficients of x are ≤ 2t; Step 2 with s = 1/2 gives N₂‖x‖.
  * n ≥ 1 and a_n ≤ Rt: u = x − V_n(x) has norm ≤ (1+K)‖x‖, vanishes at places ≤ n, so all its coefficients are ≤ Rt,
    and it agrees with x at places > 2n. Step 2 with s = 1/R gives N₃(1+K)‖x‖.
  * n ≥ 1 and a_n > Rt: by the induction hypothesis for n at height Rt, J = 2t Σ_{j≤n} x_{k_j} has norm ≤ (2T/R)‖x‖. Let
    y = x − V_n(x) + J. Its coefficients are 2t at places ≤ n, and those of modulus > 2t lie at places in (n,p]. Let P be the
    set of these, L = |P| ≤ p−n ≤ n. Let Q consist of L of the first n indices. Subtract from y the vector of (H) for P, Q, τ = 2t
    (nothing if L = 0). The result z has norm ≤ (1+K)‖y‖, all coefficients ≤ 2t, and agrees with x at places > 2n.
    Step 2 with s = 1/2 gives the bound N₂(1+K)(1+K+2T/R)‖x‖ ≤ (N₂(1+K)² + T/4)‖x‖.

The sum is at most (T/2 + α + N₂(1+K)² + N₃(1+K) + T/4)‖x‖ = T‖x‖.

## Step 4. Quasi-greediness

Let m = 2n ≥ 2, t = a_{2n}, let σ_j be the sign of x*_{k_j}(x), w_j the weights of V_n. Put

y = x − V_n(x) + Σ_{j≤2n} w_j t σ_j x_{k_j}.

By Step 3, ‖y‖ ≤ (1+K+T)‖x‖. The coefficients of y at places j ≤ 2n have modulus (1−w_j)a_j + w_j t ≥ t, with equality
to t for j ≤ n; at all other places they are those of x, hence ≤ t. So (H) applies with P = {k_{n+1},…,k_{2n}}, Q = {k_1,…,k_n}, τ = t:
the second half comes *first* in a greedy ordering of y. The Q-part of (H) together with the terms w_j tσ_j x_{k_j}, n < j ≤ 2n, is a
combination with coefficients ≤ t, bounded by T‖x‖ (Step 3). Therefore

‖Σ_{n<j≤2n} (1−w_j) x*_{k_j}(x) x_{k_j}‖ ≤ (K(1+K+T) + T)‖x‖.

Adding V_n(x) gives exactly G_{2n}(x) = Σ_{j≤2n} x*_{k_j}(x) x_{k_j}. Thus ‖G_{2n}(x)‖ ≤ (K + K(1+K+T) + T)‖x‖. For odd m add one
term, at most α‖x‖. ∎

## Verification

The Lean file contains the definitions as in the paper, the statement of both questions, and the whole proof above, for `RCLike`
scalars (ℝ and ℂ). (Its final constant has 2T instead of T; this does not matter.) No numerical experiments were made.

## Remaining uncertainty

The mathematics is machine-checked; what a reader should compare is the Lean `Statement` with the paper. Novelty: searches by
arXiv number, title, authors and content found no earlier answer, but Zenodo, the Palomar registry, Semantic Scholar and
citation lists could not be opened, and some GitHub issue searches were refused.

## References

1. arXiv:2504.13350v2 (the source; definitions, Sections 4–7 read).
2. F. Albiac, J. L. Ansorena, M. Berasategui, *Elton's near unconditionality of bases as a threshold-free form of greediness*,
   J. Funct. Anal. 285 (2023), and S. J. Dilworth, N. J. Kalton, D. Kutzarova, *On the existence of almost greedy bases in Banach
   spaces*, Studia Math. 159 (2003): cited in the source for near unconditionality; not consulted, and not used in the proof.
