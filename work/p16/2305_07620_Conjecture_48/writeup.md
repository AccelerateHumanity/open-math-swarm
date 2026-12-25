# Conjecture 48 of "Cyclotomic generating functions" is false

**Source.** S. C. Billey, J. P. Swanson, *Cyclotomic generating functions*, arXiv:2305.07620v3, Section 6.1, Conjecture 48.

**Statement.** Φ⁺ is the monoid of basic cyclotomic generating functions: polynomials with nonnegative integer coefficients that are products of cyclotomic polynomials Φ_n(q) with n ≥ 2 (Definition 3, Lemma 46). Φ^uni is the submonoid of those with unimodal coefficient sequence. *Conjecture 48: any f ≠ 1 in Φ^uni has a factor Φ_p(q) for some prime p.* The authors checked it up to degree 50.

**Verdict.** False. The Lean disproof (`solution.lean`) was accepted by our checker, id `own_arXiv_2305_07620_Conjecture_48_7ecfb53a`, using only the axioms propext, Classical.choice and Quot.sound.

## Counterexample

f = Φ_4^8 · Φ_9^7 · Φ_30^2, of degree 8·2 + 7·6 + 2·8 = 74, where

- Φ_4 = 1 + q^2
- Φ_9 = 1 + q^3 + q^6
- Φ_30 = 1 + q − q^3 − q^4 − q^5 + q^7 + q^8

f is palindromic, being a product of palindromic polynomials. Its coefficients in degrees 0..37 are

1, 2, 9, 21, 46, 99, 177, 308, 517, 778, 1175, 1680, 2263, 3039, 3876, 4741, 5786, 6694, 7565, 8485, 9088, 9598, 10116, 10258, 10457, 10749, 10874, 11203, 11883, 12466, 13352, 14610, 15632, 16725, 18040, 18646, 19175, 19604.

They are positive and increasing, so by symmetry f is unimodal, and f ∈ Φ^uni. As a check, the coefficients sum to f(1) = 2^8·3^7 = 559872.

The Φ_n are irreducible and pairwise distinct over Q. By unique factorisation the only cyclotomic factors of f are Φ_4, Φ_9 and Φ_30, and none of 4, 9, 30 is prime. ∎

`verify.py` recomputes everything in plain integer arithmetic.

## Smaller examples (computer search, not in Lean)

- Degree 60: Φ_4^3 Φ_8^2 Φ_9^3 Φ_25 Φ_30, with coefficients up to the middle
  1, 1, 3, 5, 7, 11, 17, 21, 29, 36, 43, 49, 60, 64, 70, 77, 80, 82, 91, 92, 97, 102, 109, 113, 123, 130, 135, 141, 147, 148, 152.
- Degree 60: Φ_4^5 Φ_8 Φ_9^3 Φ_25 Φ_30.
- Degree 62: Φ_4^8 Φ_9^5 Φ_20 Φ_30.

`small.py` checks these three. `search.cpp` found no example of degree at most 59 among products with at most 7 distinct indices, all at most 66. That search is not exhaustive (larger indices and more distinct factors are not covered), so **the minimal degree is not determined**. It is at most 60, and above 50 if the authors' check is right.

## The log-concave version is false too

The sentence before the conjecture suggests a prime factor is also needed for log-concave CGFs. The f above is not log-concave, but f^4 = Φ_4^32 Φ_9^28 Φ_30^8, of degree 296, has positive coefficients and is log-concave, and it has the same cyclotomic factors. `lcpower.py` checks this, and `logconcave.lean` proves it (theorem `logConcave_counterexample`). That file compiles without errors, but it was only compiled, not submitted as a separate checker entry. No minimality is claimed.

## Lean

`Statement` quantifies over f : ℤ[X] that are products of cyclotomic polynomials over a multiset of indices ≥ 2, have nonnegative coefficients, are unimodal (weakly increasing up to some m, weakly decreasing after it), and differ from 1. `solution : ¬ Statement` multiplies coefficient lists, checks them by kernel evaluation, and uses irreducibility of the cyclotomic polynomials.

## Prior art and uncertainty

The counterexample was supplied by an earlier scouting search of this project; it was recomputed independently here. No earlier solution was found by web search or by the tracker lookup. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and some GitHub issue searches were rate-limited. The scout reported that arXiv:2603.22226, which solves a problem of Billey and Swanson, treats Problem 60 and not this conjecture; that paper was not reopened here.

## Reference

- S. C. Billey, J. P. Swanson, *Cyclotomic generating functions*, arXiv:2305.07620.
