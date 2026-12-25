# Arxiv.«2611.00868».half_stability_conjecture: solved in the literature (preprints)

**Formal statement.** For all n, balanced f : {0,1}^n -> {0,1}, 1/2 <= α < 1, 0 <= ρ <= 1:
(((1+ρ)/2)^α + ((1-ρ)/2)^α)/2 <= E[(T_ρ f)^α]. Here `Balanced` says 2·#{f = true} = 2^n, which is
impossible for n = 0, so that case is vacuous. All bases of the real powers are >= 0 and α > 0, so
0^α = 0 and there are no junk values. The formal statement is the conjecture as stated in the paper.

**Two preprints prove exactly this statement.**
1. Vu Khac Ky, *A Proof of the Asymmetric Half-Order Noise Stability Conjecture on the Boolean Cube*,
   arXiv:2612.22557 (14 Dec 2026), source https://github.com/vukhacky/half-order-stability
   (commit 65a0721). Theorem 1.1 is α = 1/2 for all n >= 1, all balanced f, all 0 <= ρ <= 1. The
   corollary labelled `power` is E Z^α >= (p^α+q^α)/2 for 1/2 <= α < 1.
2. Lei Yu, *Noise Stability on the Hypercube: Order 1/2* (14 Dec 2026), a revision of the source paper,
   https://github.com/lei-yu/AI-Math/tree/main/NoiseStability (commit 091d615). Theorem `thm:main` is
   α = 1/2; Theorem `thm:tsallis` covers 1/2 <= α <= 2 and states that the 1/2-stability conjecture holds.

**What was checked here.** The statements were read in the LaTeX sources of both repositories, and match
the formal statement. The step from α = 1/2 to 1/2 < α < 1 was checked; an equivalent argument:
let 0 < b < a be the dictator's values (a+b = 1), D uniform on {a,b}, Z = T_ρ f. Take
F(t) = C - c0 t^(1/2) + t^α - c1 t + c2 t^2 with double zeros at a and b. By the generalized Descartes
rule (five exponents 0 < 1/2 < α < 1 < 2, four zeros with multiplicity) the coefficients alternate in
sign, so c0, c2 > 0, there are no further zeros, and F >= 0 on t >= 0. Hence E F(Z) >= 0 = E F(D).
As E Z = E D, E Z^2 <= E D^2 (Fourier) and E sqrt(Z) >= E sqrt(D) (order 1/2),
E Z^α >= E D^α + c0 (E sqrt Z - E sqrt D) + c2 (E D^2 - E Z^2) >= E D^α.
The cases ρ = 0 and ρ = 1 are equalities.

**What remains uncertain.** The order-1/2 theorem was NOT verified here. Both proofs are long, recent,
not peer-reviewed as far as we could see, and computer-assisted; their verification programs were not run.
Yu's repository says its manuscripts are not fully validated. Ky's repository says that its Lean
formalization does not cover the full theorem (all ρ, but at most twelve active coordinates).
The separate Google Research Lean proof (arXiv:2612.11578) is for the symmetric inequality only and
does not settle this one-sided statement. The arXiv pages themselves could not be opened.
