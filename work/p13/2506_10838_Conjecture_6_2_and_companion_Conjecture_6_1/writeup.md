# Conjecture 6.2 of arXiv:2506.10838 (Liu, Li, Liu, Sha), with a partial result on Conjecture 6.1

**Source.** Z. Liu, X. Li, W. Liu, M. Sha, *Three integers arising from Bézout's identity and resultants of integer polynomials*, arXiv:2506.10838 (v3, Dec 2026), Section 6.

**Verdict.** Conjecture 6.2 is **proved**, including the claim implicit in it that the limit exists. For Conjecture 6.1 I prove only the upper half, in the stronger form `limsup < 6/π²` for every `(m,n) ≠ (1,1)`. I did not prove that the limit `ρ_BR` exists or that it is positive. The argument is a standard local-density (Ekedahl-type) sieve. It needs no deep input, because for the condition `B = r` only primes dividing both leading coefficients matter.

## Notation and exact statement

`f, g ∈ Z[x]` are coprime (no common root, equivalently `Res(f,g) ≠ 0`), with `m = deg f ≥ 1` and `n = deg g ≥ 1`. The quantities are:

- `B(f,g)`: the lcm of the denominators of the unique `p, q ∈ Q[x]` with `pf + qg = 1`, `deg p < n`, `deg q < m`.
- `r(f,g)`: the positive generator of `(fZ[x] + gZ[x]) ∩ Z`.
- `R = |Res(f,g)|`.
- `d = gcd(L(f), L(g))`.

Put `k = m+n+2`. Identify a pair with its coefficient vector `x = (a_0..a_m, b_0..b_n) ∈ Z^k`. Let `X(H)` be the box with `a_m, b_n ∈ [1,H]` and all other coordinates in `[-H,H]`, so `#X(H) = H²(2H+1)^{m+n}`. Then `S_{m,n}(H) = {x ∈ X(H) : Res ≠ 0}`.

**Conjecture 6.2.** For all `m, n ≥ 1` the limit `ρ_Br(m,n) = lim_H #{x∈S(H): B=r}/#S(H)` exists, and `6/π² < ρ_Br(m,n) < 1`.

The brief given to me is accurate.

For a prime `ℓ` and a nonzero rational `t`, `v_ℓ` is the ℓ-adic valuation. We have `v_ℓ(B) = max(0, max over coefficients c of p, q of −v_ℓ(c))`. Since `r | B` (paper, (1.3)), `B = r` iff `v_ℓ(B) = v_ℓ(r)` for every prime `ℓ`. Call `x` **ℓ-good** if this holds at `ℓ`. `Z_(ℓ)` is the ring of rationals with denominator prime to `ℓ`.

## Lemma A (primes not dividing `d`)

*If `ℓ ∤ d`, then `x` is ℓ-good.*

*Proof.* Without loss of generality `ℓ ∤ L(f)`. Take `P, Q ∈ Z[x]` with `Pf + Qg = r`. Since `L(f)` is a unit in `Z_(ℓ)`, divide in `Z_(ℓ)[x]`: `Q = sf + Q_1` with `deg Q_1 < m`. Then `(P+sg)f + Q_1 g = r`. Here `deg(Q_1 g) < m+n`, so `deg(P+sg) < n`. By uniqueness of the Bézout pair, `p = (P+sg)/r` and `q = Q_1/r`. All their coefficients have `v_ℓ ≥ −v_ℓ(r)`, so `v_ℓ(B) ≤ v_ℓ(r)`. The reverse inequality holds because `r | B`. ∎

(This is the local form of the paper's Thm 4.1 and Cor 4.2.)

## Lemma B (local constancy)

*Let `x, y ∈ Z^k` with `y ≡ x (mod ℓ^N)` and `N > e := v_ℓ(Res(x))`, where `Res(x) ≠ 0`. Then:*
- *`v_ℓ(Res(y)) = e`;*
- *`v_ℓ(B(y)) = v_ℓ(B(x))`;*
- *`v_ℓ(r(y)) = v_ℓ(r(x))`.*

*Proof.* `Res` is an integer polynomial in the coefficients, so `Res(y) ≡ Res(x) (mod ℓ^N)`. This gives the first claim.

*B.* The coefficient vector of `(p,q)` solves `S^T u = e_1`, where `S` is the Sylvester matrix. So `u_i = A_i/Res`, where the `A_i` are integer polynomials in the coefficients (cofactors). Hence `v_ℓ(B) = max(0, e − min_i v_ℓ(A_i))`. For each `i`, either `v_ℓ(A_i(x)) < N`, and then `v_ℓ(A_i(y)) = v_ℓ(A_i(x))`; or both valuations are `≥ N > e`. In either case `min(v_ℓ(A_i(·)), e)` is the same at `x` and at `y`, so the two values of `v_ℓ(B)` agree.

*r.* Let `I_x = (f_x, g_x) Z_(ℓ)[x]`. Clearing denominators shows `I_x ∩ Z_(ℓ) = r(x) Z_(ℓ)`, so `v_ℓ(r(x)) = min v_ℓ(I_x ∩ Z_(ℓ))`. Now `Res(x) ∈ I_x` (paper, Thm 2.1), so `ℓ^e ∈ I_x`. Hence `f_y = f_x + ℓ^N h ∈ I_x`, and likewise `g_y ∈ I_x`, so `I_y ⊆ I_x`. By symmetry (`v_ℓ(Res(y)) = e`), `I_y = I_x`. ∎

## Lemma C (the zero set of the resultant is small ℓ-adically)

Let `z_{ℓ,N}` be the fraction of classes `c ∈ (Z/ℓ^N)^k` with `Res(c) ≡ 0 (mod ℓ^N)`. Then `z_{ℓ,N} → 0` as `N → ∞`.

*Proof.* `z_{ℓ,N} = μ{x ∈ Z_ℓ^k : v_ℓ(Res(x)) ≥ N}`, where `μ` is Haar measure. These sets decrease to `{Res = 0}`. The zero set of a nonzero polynomial `F ∈ Z_ℓ[x_1..x_k]` has measure 0, by induction on `k` and Fubini. Write `F = Σ_j F_j(x') x_k^j` with some `F_j ≠ 0`. Off the null set `{F_j = 0}`, the polynomial `x_k ↦ F(x', x_k)` is nonzero and has finitely many roots. `Res` is a nonzero polynomial, since `Res(x^m, x^n+1) = 1`. ∎

## Local densities

Fix a prime `ℓ` and a level `N`. Call a class `c` mod `ℓ^N` *determined* if `Res(c) ≢ 0 (mod ℓ^N)`. By Lemma B, all integer lifts of a determined class have `Res ≠ 0` and the same ℓ-goodness. Let `g_{ℓ,N}` be the fraction of determined good classes.

- A determined good class at level `N` has only determined good lifts at level `N+1`. Hence `g_{ℓ,N}` is nondecreasing in `N` and converges to some `γ_ℓ ≤ 1`.
- By Lemma A, every determined class with `¬(ℓ | a_m ∧ ℓ | b_n)` is good. Hence `g_{ℓ,N} ≥ 1 − ℓ^{-2} − z_{ℓ,N}`, and so `γ_ℓ ≥ 1 − ℓ^{-2}`.

## Theorem 1. The limit `ρ_Br(m,n)` exists and equals `∏_ℓ γ_ℓ`.

*Counting facts.*

(i) For a fixed modulus `Q` and class `c`, `#{x ∈ X(H) : x ≡ c (mod Q)} = #X(H)/Q^k + O_Q(H^{k-1})`.

(ii) `#(X(H) \ S(H)) ≤ (m+n)#X(H)/H` (Schwartz–Zippel: `Res` is nonzero of total degree `m+n`, and every coordinate ranges over at least `H` values). Hence `#S/#X → 1`.

(iii) `#{x ∈ X(H) : ℓ | a_m, ℓ | b_n} ≤ #X(H)/ℓ²`.

Let `E(H) = {x ∈ S(H) : B = r}`. Fix `M ≥ 2` and `N`. Let `Q = ∏_{ℓ≤M} ℓ^N` and use CRT.

*Upper bound.* If `x ∈ E(H)`, then for each `ℓ ≤ M` the class of `x` mod `ℓ^N` is either not determined, or determined and good. By (i), `limsup #E/#X ≤ ∏_{ℓ≤M} (g_{ℓ,N} + z_{ℓ,N})`.

*Lower bound.* Suppose that for every `ℓ ≤ M` the class of `x` is determined and good, and that no prime `ℓ > M` divides both `a_m` and `b_n`. Then `Res(x) ≠ 0` and `x` is ℓ-good for every `ℓ` (for `ℓ > M` by Lemma A). So `x ∈ E(H)`. By (i) and (iii), `liminf #E/#X ≥ ∏_{ℓ≤M} g_{ℓ,N} − Σ_{j>M} j^{-2}`.

*Conclusion.* Let `N → ∞` (Lemma C). Then `∏_{ℓ≤M} γ_ℓ − Σ_{j>M} j^{-2} ≤ liminf ≤ limsup ≤ ∏_{ℓ≤M} γ_ℓ`. The partial products decrease, so they converge to `Γ = ∏_ℓ γ_ℓ`. Letting `M → ∞` shows that the limit exists and equals `Γ`. Finally, divide by `#S ~ #X` using (ii). ∎

## Two explicit 2-adic families (valid for all `m, n ≥ 1`)

By symmetry (`B` and `r` are symmetric in `f, g`), state only the case `m ≤ n`. For `m > n`, swap the roles of `f` and `g` (the degrees stay `m` and `n`).

**(a) `2 | d` and `B` odd.** Take `f_0 = 2x^m` and `g_0 = 2x^n + 3`.
- They are coprime, because `g_0(0) = 3`.
- `g_0 = x^{n−m} f_0 + 3`, so `p = −x^{n−m}/3` and `q = 1/3` satisfy `pf_0 + qg_0 = 1`, with `deg p = n−m < n` and `deg q = 0 < m`. Hence `B = 3`, and `r | 3`.
- `Res = 2^n·3^m`, so `v_2(Res) = n`.
- So `x_0` is 2-good, with `v_2(B) = v_2(r) = 0`, and `d = 2`.
- By Lemma B with `N_0 = n+1 ≥ 2`, every `y ≡ x_0 (mod 2^{N_0})` is determined at level `N_0` and 2-good. Each such `y` has leading coefficients `≡ 2 (mod 4)`, so `2 | d(y)`.

**(b) `B ≠ r` at 2.** Take `f_1 = 4x^m` and `g_1 = 2x^n + 1`.
- `p = −x^{n−m}/2` and `q = 1` satisfy `pf_1 + qg_1 = −2x^n + 2x^n + 1 = 1`. Hence `B = 2`.
- `(g_1 − 1)² = 4x^{2n} = x^{2n−m} f_1`, so `1 = 2g_1 − g_1² + x^{2n−m} f_1 ∈ I`. Hence `r = 1`.
- `Res = 4^n`.
- By Lemma B with `N_1 = 2n+1`, every `y ≡ x_1 (mod 2^{N_1})` is determined and **not** 2-good.

(This generalizes the paper's Prop 6.3.)

## Theorem 2 (Conjecture 6.2). `6/π² < ρ_Br(m,n) < 1` for all `m, n ≥ 1`.

*Proof.* For `N ≥ N_1`, the `2^{-N_1 k}` fraction of classes lying over `x_1` are determined and bad. So `g_{2,N} ≤ 1 − 2^{-N_1 k}`. Since every `γ_ℓ ≤ 1`, `ρ = Γ ≤ γ_2 ≤ 1 − 2^{-N_1 k} < 1`.

For `N ≥ N_0`, two families of classes are determined and good:
- the classes lying over `x_0` (fraction `2^{-N_0 k}`), all of which have `2 | d`;
- the determined classes with `2 ∤ d` (fraction `≥ 3/4 − z_{2,N}`).

These are disjoint. So `γ_2 ≥ 3/4 + 2^{-N_0 k}`. Using `γ_ℓ ≥ 1 − ℓ^{-2}` for odd `ℓ` and `∏_ℓ (1 − ℓ^{-2}) = 6/π²`, we get `ρ ≥ γ_2 ∏_{ℓ odd} (1 − ℓ^{-2}) ≥ (3/4 + 2^{-N_0 k})·8/π² > 6/π²`. ∎

Explicitly: `1 − ρ_Br(m,n) ≥ 2^{-(2max(m,n)+1)(m+n+2)}` and `ρ_Br(m,n) − 6/π² ≥ (8/π²)·2^{-(max(m,n)+1)(m+n+2)}`. These bounds are very weak but positive.

## Partial result on Conjecture 6.1

**Theorem 3.** For `(m,n) ≠ (1,1)`, `limsup_H #{x ∈ S(H) : B = R}/#S(H) < 6/π²`. In particular, if `ρ_BR(m,n)` exists, then `ρ_BR(m,n) < 6/π²`.

*Proof.* If `B = R`, then `d = 1`, because `dB | R` (paper, Thm 3.1). Then `B = r` (Lemma A), and so `r = R`.

Without loss of generality `n ≥ 2`. Take `f_2 = 2(x^m+1)` and `g_2 = x^n + 2`. Then `d = 1`.
- `Res(f_2, g_2) = 2^n Res(x^m+1, g_2)`, and `Res(x^m+1, g_2) ≡ Res(x^m+1, x^n) = ±1 (mod 2)`. Hence `v_2(R) = n`.
- `g_2` is monic, and the norm of `u = x^m+1` in `Z_(2)[x]/(g_2)` is `±Res(g_2, u)`, which is odd. So `u` is invertible there: `hu = 1 + Q g_2` with `h, Q ∈ Z_(2)[x]`. Then `h f_2 − 2Q g_2 = 2`, so `2 ∈ I_(2)` and `v_2(r) ≤ 1 < n = v_2(R)`.
- By Lemma B, every `y ≡ x_2 (mod 2^{n+1})` has `2 ∤ d` (`L(g)` is odd) and `r ≠ R`.

Now argue as in the upper bound of Theorem 1, with the condition "`ℓ ∤ d`" at the odd primes `ℓ ≤ M` and the condition "`2 ∤ d` and `v_2(r) = v_2(R)`, or not determined" at 2. (`v_2(R)` is also constant on such classes.) This gives `limsup ≤ (3/4 − 2^{-(n+1)k})·8/π² < 6/π²`. ∎

**Still open in Conjecture 6.1:** that the limit `ρ_BR` exists and that `ρ_BR > 0`. Both need control of `ℓ² | Res` for large `ℓ` (squarefree values of the resultant), which this argument does not provide.

## Verification

`verify.py` (in this folder) was run for all `1 ≤ m, n ≤ 6`. It checks, exactly with sympy:
- `B = 3` and the resultant value for family (a);
- `B = 2`, the resultant, and the identity `(g−1)² = x^{2n−m} f` for family (b);
- for family (c), `v_2(Res) = n` and an explicit integer identity `P f + Q g = 2D` with `D` odd.

It also checks that 300 random perturbations of family (a) mod `2^{max(m,n)+1}` keep `B` odd and `d` even. All checks passed.

## Uncertainty and status

- The arguments are elementary and were re-derived step by step.
- The main points where an error could hide are Lemma B (local constancy) and the bookkeeping in Theorem 1; both were checked carefully.
- Lean: only the statement is formalized, in `draft.lean`, which compiles with `sorry`. The density sieve was not formalized.
- Prior art: `prior.py` found nothing, but its GitHub queries hit rate limits and Zenodo, the Palomar registry and the citing-papers lookup were blocked. Web searches found only the paper itself.

## References

- Liu, Li, Liu, Sha, arXiv:2506.10838.
- T. Ekedahl, An infinite version of the Chinese remainder theorem (1991).
- B. Poonen, M. Stoll, A local-global principle for densities (1999).

## Lean formalization attempt (second pass)

- The argument above was re-checked step by step (Lemmas A, B, C, the monotonicity of `g_{ℓ,N}`, the upper and lower sieve bounds, and both 2-adic families). No gap was found.
- The Lean statement in `draft.lean` was compared with the paper's text (Section 1 definitions of `B`, `r`; Section 6 definition of `S_{m,n}(H)`, `ρ_Br`, Conjecture 6.2). It matches: `B` is the least positive `b` with `Pf+Qg=b` and `deg P < deg g`, `deg Q < deg f` (equivalent to the lcm of denominators by uniqueness of the rational Bézout pair), `r` is the least positive integer in `(f,g)Z[x]`, "coprime" is coprimality in `Q[x]`, the box has leading coefficients in `[1,H]` and the rest in `[-H,H]`. The file compiles (with `sorry`) under the checker's probe.
- A full proof was not formalized. The checker's Mathlib has only the basic definition of `Polynomial.resultant` (no `Res ∈ (f,g)`, no Cramer/adjugate description of the Bézout pair, no `Res ≠ 0 ↔ coprime`), and the sieve additionally needs Haar-measure or counting control of `{Res ≡ 0 mod ℓ^N}`, multidimensional CRT box counting, Schwartz–Zippel on a box, and the Euler product `∏(1-ℓ^{-2}) = 6/π²`. This is estimated at several thousand lines and was not attempted beyond the statement.
