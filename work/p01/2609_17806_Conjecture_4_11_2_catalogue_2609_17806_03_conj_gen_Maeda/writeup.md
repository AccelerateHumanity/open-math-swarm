# arXiv:2609.17806, Conjecture 4.11(2) ("generalized Maeda conjecture for weight 2"): the literal statement is false

## Source and exact statement

*Effective Hecke eigenvalue equidistribution over the Atkin–Lehner subspaces* (arXiv:2609.17806v1), Conjecture 4.11:

> (1) The Hecke polynomials T_p^{new,σ}(N,2)(x) are irreducible for 100% of N.
> (2) There exists a d_0 such that Q(a_p(f)) = K_f for all newforms f ∈ S_2^{new,σ}(N) with [K_f:Q] ≥ d_0 and all primes p ∤ N.
> This conjecture comes from [25, Conjecture A, Question 4] (K. Martin, *An on-average Maeda-type conjecture in the level aspect*).

Here K_f = Q(a_n(f) : n ≥ 1). S_2^{new,σ}(N) is the part of S_2^{new}(Γ_0(N)) on which each W_ℓ (ℓ | N) acts by σ(ℓ). In (2) no restriction is put on N; Remark 4.12 and Proposition 4.13 ("suppose the conclusion holds for N") treat (2) as a statement about each level. Martin's source restricts to squarefree N. Every newform of trivial character is an eigenform of every W_ℓ with eigenvalue ±1, so it lies in some S_2^{new,σ}(N). Statement (2) therefore says: **there is a d_0 such that for every N, every weight-2 newform f of level N with trivial character and [K_f:Q] ≥ d_0, and every prime p ∤ N, we have Q(a_p(f)) = K_f.**

## Verdict

As printed (any N), the statement is **false**. Weight-2 CM newforms of level q², for primes q ≡ 7 (mod 8), have coefficient fields of unbounded degree and a_ℓ = 0 for every inert prime ℓ. This does not touch the intended statement for squarefree N, where CM newforms with trivial character do not occur. That version remains open.

## Counterexample

Fix d_0 ≥ 2. Choose a prime q ≡ 7 (mod 8) with log_2(q+1) − 2 ≥ 2d_0; Dirichlet's theorem gives infinitely many. Let K = Q(√−q). Then d_K = −q, O_K^× = {±1}, and 2 splits as 𝔭 𝔭̄ because −q ≡ 1 (mod 8).

**Step 1 (Hecke character).** Let ε : (O_K/(√−q))^× = F_q^× → {±1} be the Legendre symbol.
- For principal ideals (α) prime to √−q, set ψ((α)) = ε(α)α.
- This is well defined: ε(−1) = (−1/q) = −1, so ψ((−α)) = ψ((α)).
- It is multiplicative on the group P of principal ideals prime to q. C^× is divisible, so ψ extends to a character of the group I of fractional ideals prime to q. There are h(−q) such extensions.
- ψ is a Hecke character of infinity type (1,0) and modulus (√−q).
- Its conductor is exactly (√−q). The only smaller modulus is (1), and a character with ψ((α)) = α for all α would give 1 = ψ((−1)) = −1.
- On rational integers n prime to q: ψ((n)) = (n/q)·n = χ_K(n)·n, using (−q/n) = (n/q).

**Step 2 (the newform).** f = Σ_𝔞 ψ(𝔞) q^{N𝔞} is a weight-2 newform for Γ_0(|d_K|·N(cond ψ)) = Γ_0(q²). Its character is n ↦ χ_K(n)ψ((n))/n = χ_K(n)² = 1. This is the standard theorem of Hecke and Shimura on theta series of primitive Hecke characters (Iwaniec, *Topics in Classical Automorphic Forms*, Thm. 12.5; Ribet 1977, §3). These are the newforms of Gross's A(q). The coefficients are a_ℓ = Σ_{N𝔞=ℓ} ψ(𝔞).

**Step 3 (a_ℓ = 0 at inert primes).** If ℓ ≠ q is inert in K, no ideal has norm ℓ, so a_ℓ(f) = 0 and Q(a_ℓ) = Q. Such ℓ exist; there are infinitely many. Also ℓ ∤ N = q².

**Step 4 (lower bound for [K_f:Q]).** Let n be the order of [𝔭] in Cl(K), write 𝔭^n = (β), and put γ = ψ(𝔭).

- **n is large.** If 𝔭^k = (δ) with k ≥ 1, then δ ∉ Q, since otherwise 𝔭^k = 𝔭̄^k. Write δ = (x + y√−q)/2 with y ≠ 0. Also x ≠ 0, since otherwise q | N(δ) = 2^k. Then 2^k = N(δ) = (x² + q y²)/4 ≥ (q+1)/4. Hence n ≥ log_2(q+1) − 2 ≥ 2d_0.
- **γ is an algebraic integer.** γ^n = ψ((β)) = ±β, so γ is an algebraic integer.
- **The degree of K(γ) over K is a multiple of n.** Let M = K(γ) and e = [M:K]. In O_M we have (γ)^n = (𝔭 O_M)^n, so (γ) = 𝔭 O_M by unique factorization. Taking norms, 𝔭^e = N_{M/K}(𝔭 O_M) = (N_{M/K} γ) is principal, so n | e. Hence [Q(γ):Q] ≥ e ≥ n.
- **Comparison with a_2.** ψ(𝔭)ψ(𝔭̄) = ψ((2)) = (2/q)·2 = 2, since q ≡ 7 (mod 8). So γ is a root of x² − a_2 x + 2 over Q(a_2) ⊆ K_f. Hence n ≤ [Q(γ):Q] ≤ 2[K_f:Q].

Therefore [K_f:Q] ≥ n/2 ≥ d_0 ≥ 2. Yet Q(a_ℓ(f)) = Q ≠ K_f for an inert prime ℓ ∤ N. So no d_0 works, and (2) is false.

## Numerical check (verify.py, run here)

For each prime q ≡ 7 (mod 8) with q < 400, `verify.py` does three things:
- it finds n = ord[𝔭] by solving x² + q y² = 2^{k+2};
- it checks n ≥ log_2(q+1) − 2;
- it computes exactly, with sympy resultants, the polynomial satisfied by a_2 = γ + 2/γ, where γ^n = ε(β)β.

In every case a_2 has an irreducible minimal polynomial of degree n. Whenever [𝔭] generates Cl(K), this degree equals h(−q). Examples:

| q | h(−q) | ord[𝔭] | deg a_2 |
|---|-------|--------|---------|
| 23 | 3 | 3 | 3 |
| 191 | 13 | 13 | 13 |
| 239 | 15 | 15 | 15 |
| 311 | 19 | 19 | 19 |
| 383 | 17 | 17 | 17 |

These degrees agree with Gross's dim A(q) = h(−q). The proof itself only uses the elementary bound in Step 4.

## Remarks and what remains uncertain

- **Reading of the quantifier.** One could read (2) as "for 100% of N", carrying over the qualifier from (1). The CM family above lives on the density-zero set {q²}, so it would not refute that reading. However:
  - the text of (2) has no such qualifier;
  - Proposition 4.13 uses (2) level by level;
  - the source [25] imposes squarefreeness, which the paper drops.

  On the literal reading, the statement is false.
- **Other counterexamples.** Non-CM newforms with a nontrivial inner twist by a quadratic χ also give counterexamples: a_p lies in a proper subfield whenever χ(p) = 1. Forms at levels divisible by squares often have such twists. I did not develop this.
- **The intended statement.** Martin's statement for squarefree N is untouched by this argument.
- **References I did not open in full.** I cite Gross and Iwaniec Thm. 12.5 from memory; the only fact used is Step 2, which is standard.
- **Lean.** I did not formalize this. Mathlib has no newforms, Hecke characters or theta-series modularity, so a faithful Lean statement is out of reach for now.

## References

- arXiv:2609.17806, Conjecture 4.11 and Remark 4.12.
- K. Martin, *An on-average Maeda-type conjecture in the level aspect*, Proc. AMS 149 (2021); arXiv:1912.06911.
- B. Gross, *Arithmetic on elliptic curves with complex multiplication*, LNM 776 (1980).
- H. Iwaniec, *Topics in Classical Automorphic Forms*, Thm. 12.5.
- K. Ribet, *Galois representations attached to eigenforms with Nebentypus*, LNM 601 (1977).
