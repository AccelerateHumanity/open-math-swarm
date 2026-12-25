# Conjectures 4.2 and 5.1 of arXiv:2410.12244 are false for every p != 2

**Source.** Teng Zhang, *From Clarkson-McCarthy inequality to Ball-Carlen-Lieb inequality*, arXiv:2410.12244v1 (16 Oct 2024), pages 15 and 17.

**Notation.** H is a complex separable Hilbert space, ||X||_p = (Tr |X|^p)^(1/p), and B_p(H) is the set of compact X with ||X||_p finite, for p > 0.

**Conjecture 4.2.** Let A, B in B_p(H). Then for p >= 2,

    2 (||A||_p^2 + ||B||_p^2)^(p/2) <= ||A+B||_p^p + ||A-B||_p^p,

and for 0 < p <= 2 the inequality is reversed.

**Conjecture 5.1.** Let A_1, ..., A_n in B_p(H). Then for p >= 2,

    n (sum_j ||A_j||_p^2)^(p/2) <= sum_{k=1}^n || sum_j w_j^k A_j ||_p^p,

and for 0 < p <= 2 the inequality is reversed. The paper prints w_j = exp((j-1) i pi / n). Its identity (5.2) needs the n-th roots of unity exp(2 (j-1) i pi / n), so the factor 2 is probably a misprint. The argument below covers both readings.

**Verdict.** Both conjectures are false, for every p > 2 and for every 0 < p < 2, as soon as dim H >= 2 (for 5.1: for every n >= 2 with dim H >= n). At p = 2 equality holds in Conjecture 4.2 (parallelogram law).

## Proof

Let e_1, ..., e_n be orthonormal in H, n >= 2, and let P_j be the orthogonal projection onto the line C e_j. Put A_j = P_j.

1. |P_j| = P_j has the eigenvalue 1 once and otherwise 0, so ||P_j||_p = 1.
2. Let |c_j| = 1 for all j and X = sum_j c_j P_j. Since P_i P_j = 0 for i != j, X*X = sum_j |c_j|^2 P_j = Q, the projection onto span(e_1, ..., e_n). Hence |X| = Q, |X|^p = Q and ||X||_p^p = Tr Q = n.
3. In Conjecture 5.1 use c_j = w_j^k. The right side is n * n = n^2 and the left side is n * n^(p/2) = n^(1+p/2). For p > 2 the left side is strictly larger, and for 0 < p < 2 it is strictly smaller. So the claimed inequality fails in both ranges.
4. Conjecture 4.2: take A = P_1, B = P_2, with coefficients (1,1) and (1,-1). The left side is 2^(1+p/2) and the right side is 4. For example, at p = 4 the claim would be 8 <= 4. QED

In matrices: A = diag(1,0), B = diag(0,1).

**Consequence for Theorem 4.7.** That theorem has the constant 2^(2-p/2) in place of 2. For A, B above, 2^(2-p/2) * 2^(p/2) = 4, so equality holds and this constant is best possible, in both ranges of p. (This uses Theorem 4.7 as stated in the paper only for the validity of the inequality.)

**Where the heuristic breaks.** The scalar inequality 2(|a|^2+|b|^2)^(p/2) <= |a+b|^p + |a-b|^p uses the parallelogram identity |a+b|^2 + |a-b|^2 = 2|a|^2 + 2|b|^2. The identity is not true for ||.||_p with p != 2 (above: 2 * 2^(2/p) against 4), so (4.2) does not give (4.3).

## Verification

- `solution.lean`: accepted by the checker as a proof of `¬ Statement` (Conjecture 4.2), using only the axioms propext, Classical.choice and Quot.sound. It works with compact operators on Hilbert spaces and Tr |X|^p defined by the continuous functional calculus, and it proves that the trace does not depend on the basis. It also contains `fails_of_two_lt` and `fails_of_lt_two` (every p != 2, every Hilbert space with two orthonormal vectors), `fails_n_of_two_lt` and `fails_n_of_lt_two` (the n-operator form), and `not_conjecture51` (Conjecture 5.1 in both readings of w_j). The optimality of the constant in Theorem 4.7 is not formalized.
- `check.py`: numerical check from singular values, p between 0.3 and 6, n = 2, 3, 5, both readings of w_j.

## Prior art and what remains uncertain

The mathematics is elementary; the value is a correction to the literature. No earlier refutation was found in web searches or in our copy of public trackers. The author's later papers arXiv:2410.21961v4 and arXiv:2602.01463v3 were searched as text and do not mention these conjectures. Their refuted three-operator conjecture (GitHub, the-omega-institute/trureturing 22304 and 22375) and the Tang-Zhang conjecture refuted in arXiv:2608.15558 are different statements. Not checked: Zenodo, the Palomar registry and Semantic Scholar (not reachable), GitHub issues by arXiv number (rate limit), and earlier versions of arXiv:2410.21961. An earlier remark on this could therefore have been missed.

## References

1. T. Zhang, arXiv:2410.12244v1.
2. T. Zhang, arXiv:2410.21961v4.
3. K. Ball, E. A. Carlen, E. H. Lieb, Sharp uniform convexity and smoothness inequalities for trace norms, Invent. Math. 115 (1994) 463-482 (cited from the source).
4. R. Bhatia, F. Kittaneh, Clarkson inequalities with several operators, Bull. London Math. Soc. 36 (2004) 820-832 (cited from the source).
