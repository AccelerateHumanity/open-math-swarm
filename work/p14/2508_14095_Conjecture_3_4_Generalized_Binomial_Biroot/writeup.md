# arXiv:2508.14095v3, Conjecture 3.4 (Generalized Binomial Biroot)

**Verdict: already solved.** No priority is claimed here.

## Statement
For all real x > 0, c > 0 and integers n >= 1, beta^n_m(x,c) -> x^(1/n) as m -> infinity, where

beta^n_m(x,c) = ( sum_{k=0}^{ceil(m/n)} C(m,nk) x^k c^(m-nk) ) / ( sum_{k=0}^{ceil(m/n)-1} C(m,nk+1) x^k c^(m-nk-1) ),

with C(m,j) = 0 for j > m. The paper proves n = 2 (Theorem 3.3) and leaves general n open.

## Who settled it
- the-omega-institute/trureturing, issue 25810 and pull request 25896 (listed with date 2026-11-02, merged), "Prove Wolford's
  complete generalized binomial biroot conjecture". Lean proof: `D5/S3/ArithSums/WolfordBinomialBiroot.lean`, theorem `result`,
  read at commit cd071c0a00d61b5475af2c9570f1c9fc8aeb2c38.
- lean4human/L4H-20261210-032746-81CA-WolfordGeneralizedBinomialBiroot, pull request 2 (listed with date 2026-12-10, merged;
  read at commit af2ae7297aa644acb6844c05a1b149a2fdb9b9fd). It restates the target and derives it from the theorem above,
  so it is not an independent proof.

## What was checked
The Lean statement was compared with the paper: same sums and ceilings, integer exponents of c, all real x, c > 0, all n >= 1,
the full limit. It also proves the denominator positive for m > 0. The value at m = 0 is set to 0, which does not affect the limit.
The proof source was read, but not compiled here. It relies on a lemma of that library (convergence of powers of a primitive
stochastic matrix), a classical theorem, whose own Lean proof was not read.

Its argument: with r = x^(1/n), the sums R_j(m) of C(m,l) c^(m-l) r^l over l = j mod n, divided by (c+r)^m, are entries of the
m-th power of a primitive doubly stochastic circulant matrix, so they tend to 1/n. For n >= 2 the numerator is R_0 and r times the
denominator is R_1, so the ratio tends to r. For n = 1 the denominator omits the constant term, and
beta = x / (1 - (c/(c+x))^m) -> x.

## Independent short check (roots of unity, as the paper suggests)
Let w run over the n-th roots of unity. Then n R_j(m) = sum_w w^(-j) (c + w r)^m, and |c + w r| < c + r for w != 1 since c, r > 0.
So n R_j(m)/(c+r)^m -> 1, with the same conclusion.

## Earlier related work
A. K. Gupta and A. K. Mittal, arXiv:math/9912090 (1999), read in full: symbol counts under 0->01, 1->12, ..., (m-1)->(m-1)0^N
are exactly these binomial sums for c = 1 and integer x = N, and convergence to N^(1/m) is justified by the dominant eigenvalue
1 + N^(1/m). So that special case was essentially known. Osler, Wright and Orchard, "Theon's ladder for any root" (2005), appears
to treat a related ladder for real radicands > 1; only search extracts were seen.

## Not searched
Zenodo, the Palomar registry and Semantic Scholar (blocked); some GitHub searches hit the rate limit.
