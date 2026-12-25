# Referee report (literature lens): Erdos1131.erdos_1131.parts.i

Verdict: refuted = true. The numbers were not contradicted. The status and prior-art statements are wrong.

## Flaw
1. "The general value M(n) remains open" and "the sources reached give no exact value for general n" overlook a public resolution claim.
   W. Howe, G. Huffman, J. Kohlmeyer, L. Kruer, "An exact algebraic construction for Erdős's interpolation minimum", 11 Nov 2026.
   https://github.com/Ghuffy1/erdos-1131-exact-minimum (commit c92a579; paper/exact-minimum.tex). The plasma-ai README also lists it as hexagonmath.org/2611.00757v1.
   - Theorem 1.1: for every n >= 2, M(n) is a specified real root of an explicit rational polynomial R_n, a coefficient of the characteristic polynomial of a rational Hermite matrix H_n(t) of order (2n(n-1)+1)^(n-1). The root index is the number of rational samples with signature 1.
   - The Lean theorem `OriginalProblem1131.full_original_problem` covers all n > 0. The committed log shows only the axioms propext, Classical.choice, Quot.sound. A text search found no sorry, admit, native_decide or axiom declaration.
   - Its functional and infimum match the Formal Conjectures ones (injective functions instead of embeddings; Lagrange.basis). n = 0 is excluded, where M 0 = 0 is trivial.
   - Read here: the main theorem and its proof in the paper, the final Lean statements and the root-selection file. NOT rebuilt or run here; no independent review was found.
   - Whether such a construction is an acceptable "answer" to part i is a judgement call (the authors themselves note that quantifier elimination already gives algebraicity and effectivity). It still has to be cited, and "remains open" cannot be stated flatly.
2. Claim (3) for n = 4 was already published, with the identical cubic 165375 L^3 - 519750 L^2 + 491040 L - 146912 and the node equation 21y^3 + 9y^2 + 3y - 1 = 0:
   P. White, "Erdős #1131: the four-node minimum, exactly", Erdős Problem a Day, 11 Aug 2026;
   https://github.com/pw/erdosproblemaday-verification, 1131/n4-exact/README.md (read).
3. Claim (1) (attainment, both endpoints in every minimizer) is Lemma 2.1 and Proposition 2.3 of Howe et al., by the same affine-hull argument; M(2) and M(3) = 8/5 are worked out in their last section.
4. According to the plasma-ai/erdos-1131 README, forum user mzn posted certified brackets for n = 2,...,5 on erdosproblems.com on 14 Aug 2026 (post not opened).
5. Brutman and Toledano (1997) computed the minima numerically for n = 3,...,100 (known from secondary sources only), so all the decimal values for n <= 7 may be there.

## What is left
No earlier source was found in what could be reached for the quartic of M(5), the degrees 20 and 27 for n = 6, 7, or the Galois / not-by-radicals statement. That statement does not conflict with Howe et al., whose value is a root of a polynomial, not a radical expression. It does not show that the question has no explicit answer.

## Contradiction with known theorems
None found. Independent random-start minimization (scratch/verify/lit1131.py) reproduces the claimed values for n = 2,...,7, and the stated roots of the cubic and quartic match. The n = 4 nodes (0.43066) differ from Fejér's 1/sqrt 5, as Szabados 1966 requires. The values are below Fejér's 2 - 2/(2n-1), and the c* asymptotics of arXiv:2612.04889 are as cited (abstract and introduction).
Not checked under this lens: the branch and bound, the Hessian enclosure, the resultants and the Galois computation.

## Needed correction
Replace "remains open" by a citation of Howe-Huffman-Kohlmeyer-Kruer (claimed, Lean source public, not rebuilt here), credit White for n = 4, and restrict any contribution to n = 5, 6, 7 and the radicals statement.

## Not opened
erdosproblems.com and its forum, Zenodo, Palomar, hexagonmath.org, erdosproblemaday.com, Brutman-Toledano 1997, Szabados 1966, ESVV 1994, preprints.org 202601.0875 (extract only). GitHub issue and pull request search was rate limited.
