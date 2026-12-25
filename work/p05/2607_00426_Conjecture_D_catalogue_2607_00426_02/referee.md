# Referee report: Conjecture D of arXiv:2607.00426

**Result: no flaw found (refuted = false).** The proof covers Conjecture D and Hypothesis E in all types. This is an AI referee's hand check plus computation, not a formal verification.

## Statement
Compared with the paper's text (Def. 1.1, 1.5, Sect. 1.3, 2.1, 2.2, 3.1, 3.5, Hypothesis E). The conventions agree: q = 1, s_0 acts on X by s_{alpha_h}, alpha_{s_0} = -alpha_h, X is the weight lattice, W_aff^+ is the set of minimal elements of W_fin x. The write-up proves the stated conjecture.

## Steps re-derived
* 2.1-2.3: ker phi is a right ideal, so HH acts on H on the right and B is the set killed by I. The error terms of H_x X_l have a factor hb and lie strictly lower in Bruhat order. S^W is central at q = 1. Correct.
* 2.4: gr_I S = Sym(X), Chevalley (top coinvariant degree N), averaged invariant lifts over Q, local nilpotency of I. Together they give H*I^{N+1} = 0. Correct.
* 3.1-3.2: the action on S, the symbols of the operators, formulas (4) and (5), and independence of the BGG operators. Correct.
* 3.3: the determinant proof is correct once "primitive" is replaced by "pairwise coprime", as Section 10 of the write-up already says. The diagonal factor is g_b = (v^-1 X_b - v)/(X_b - 1), and each positive b occurs |W|/2 times. The augmented determinant is a power of v^-1 - v up to sign, so it is nonzero in every field with v^2 != 1, whatever the characteristic.
* 3.4 and 4: correct. Cosets of equal length do not interfere, because the error terms lie in strictly shorter cosets.
* 5: zbar(zbar^-1(E)) = E, and H_{w0}*E = hb^N |W|. The induction is finite. Correct.
* 6: A/(p) is a domain, so the reduction embeds in H_k and is nonzero. The case v^2 = 1 forces p = v-1 or v+1 up to a unit and k = Q, where 3.4 applies. The prime 2 falls under the case v^2 != 1. Correct.
* 7: correct.

Chevalley's theorem, the standard BGG facts and PBW were used as known results.

## Computation
`referee/ref.py` is separate code (left recursion with full PBW expansions, alcove-point model of W_aff). It builds B_w by the recipe of Section 5 in exact arithmetic over Q[v,1/v]. It asserts that b_z has coefficient 1 at H_z and is in B, and that B_w is in B, has integer coefficients, has the required W_aff^+ coefficients, and has top length l(w). All assertions passed (`referee/out.txt`):

| type | l(w) <= | number of w |
|---|---|---|
| A2 | 8 | 25 |
| B2 | 7 | 15 |
| G2 | 8 | 13 |
| A3 | 5 | 16 |
| B3 | 3 | 5 |
| C3 | 3 | 5 |

The element B_{sut} in type B2 agrees with the formula in Appendix A.5 of the paper.
A first run of `ref.py` stopped at its "not in B" assertion. The cause was an aliasing bug in that script (a coefficient was changed while it was being subtracted), not the proof. It was fixed by copying the coefficient, and a separate test of b_z before subtraction was added.
The author's `check.py` was rerun for A2, B2 and G2. The B3 and C3 output was read, not rerun.

## Prior art
Five web searches (title, author, content, with proved / solved / counterexample) found only the source paper, which proves A_n, B2 and G2. `cloud/prior.py` found nothing that settles the statement, but coverage is incomplete: most GitHub issue searches were refused by the rate limit, and Zenodo, Semantic Scholar and the Palomar registry are blocked here. So novelty is likely but not established.
