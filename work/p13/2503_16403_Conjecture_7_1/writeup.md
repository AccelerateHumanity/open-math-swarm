# arXiv:2503.16403, Conjecture 7.1: already settled (false)

**Source.** L. Ferroni, A. H. Morales, G. Panova, *Skew shapes, Ehrhart positivity and beyond*, arXiv:2503.16403v3, Conjecture 7.1.

**Statement.** If the largest antichain of a finite poset P has exactly two elements, all coefficients of its order
polynomial Omega(P;t) (number of order-preserving maps P -> {1,...,t}) are nonnegative.

**Verdict: already solved, in the negative, by others.** No novelty is claimed here; this folder only re-checks their examples.

## Published counterexamples

1. **B. Li, R. A. Rahmani**, *Signs and roots of order polynomials of width-two posets*,
   https://github.com/brandonlign/width-two (LaTeX source partly read, commit caf15a3, 24 Dec 2026).
   Chains A_1<...<A_22, B_1<...<B_21 with A_1<B_17 and A_13<B_18. Linear coefficient **-2098/3179576907**.
   They also state that at most seven cross-chain comparable pairs always give nonnegative coefficients, eight can
   fail, and a counterexample exists at every size N >= 43 (these further theorems were not checked here).
2. **T. Correia**, *Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes, and Periodic Skew Diagrams*,
   Zenodo 10.5281/zenodo.25343714 (seen only as a search extract; zenodo.org is blocked on this machine).
   Chains a_1<...<a_21, b_1<...<b_22 with b_1<a_16 and b_15<a_17. Linear coefficient **-3005753/608359048206**.
   The extract gives only "lengths 21 and 22"; 21 for the a-chain is our reading, and it reproduces the published value
   (the other assignment also gives a negative value, but a different one).
3. **I. Mogensen**, *A width-two poset with a negative order-polynomial coefficient*, Zenodo 10.5281/zenodo.24663472:
   a 56-element example (search extract only, not checked).

We did not determine who was first.

## Independent check

`verify.py` (standard library, exact rationals, written from the definitions, no code from the sources) lists the order
ideals and computes the linear coefficient in two ways:
- c1 = sum_k (-1)^(k-1) e_k / k, with e_k the number of strict chains of ideals of length k from the empty ideal to P
  (from Omega(P;t) = sum_k e_k binom(t,k));
- counting the maps for t = 0,...,43 by multichains of ideals and interpolating, which gives every coefficient.

The interpolated polynomial is also compared with brute force on two small posets. For examples 1 and 2 both methods return
exactly the values above, and degree 1 is the only negative degree. Both posets are unions of two chains, and contain
incomparable pairs, so their width is exactly 2.

## Limits

No Lean formalization was made, because the result belongs to others. The preprints are not known to be peer reviewed, but the
counterexamples stand on the finite computation in `verify.py`. The two other GitHub hits from the prior-art lookup
(issue 105 in 1337isnot1337/solved-conjectures, PR 170926 in lefttosolve2/open-math-agents) could not be opened.
