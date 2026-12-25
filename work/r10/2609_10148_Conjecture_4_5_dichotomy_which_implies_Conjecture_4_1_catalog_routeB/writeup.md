# arXiv:2609.10148, Conjecture 4.5 (dichotomy) and Conjecture 4.1: route B

## Source and statement
J. Li, H. Long, X. Liang, *Inverse theorems and non-arithmetic critical pairs for restricted sumsets in Z_p*, arXiv:2609.10148v4 (26 Nov 2026).

Notation: A^+B = {a+b : a in A, b in B, a != b}. A pair (A,B) with |A|=k != |B|=l is *critical* if |A^+B| = k+l-2 <= p-2.

* **Conjecture 4.5.** Let (A,B) be critical with l >= 3, k >= l+3 and k+l <= p. Then |A+B| is k+l-1 or p.
* **Conjecture 4.1.** If in addition k+2l <= p+1, then A and B are arithmetic progressions with a common difference, and B is the first l or the last l terms of A.

The brief states both correctly. Proposition 4.6 of the paper derives 4.1 from 4.5.

## Verdict: already solved, affirmatively
The conjectures are settled by **Weilin Zhang and Hongjian Li, "Critical Pairs for Mixed Restricted Sumsets in Prime Fields", arXiv:2609.23343v1 (20 Sep 2026)**: Theorem 1.1, Proposition 3.1 and Proposition 2.2. That paper's v1 is dated before v4 of 2609.10148, but 2609.10148 does not cite it.

How the result gives Conjecture 4.5:

1. **Case k+l = p.** Cauchy-Davenport gives |A+B| >= min(p, k+l-1) = p-1. So |A+B| is p-1 = k+l-1 or p. This case is trivial.
2. **Case k+l <= p-1.** Zhang-Li Proposition 3.1 says: if b >= 3, a >= b+3 and a+b <= p-1, then every critical pair is, up to a common affine map x -> ux+v, one of two pairs:
   * ([0,a-1],[0,b-1]), which has |A+B| = a+b-1;
   * the single orbit p = 13, A* = {0,1,3,4,5,6,10}, B* = {0,1,4,6}, which has A*+B* = Z_13 (checked by computer).

   Common affine maps preserve |A+B|, so the dichotomy follows.
3. **Conjecture 4.1** then follows by Prop. 4.6 of 2609.10148. Directly: the exceptional orbit has k+2l = 15 = p+2, which is outside the range.

### Structure of the Zhang-Li proof (read in full in the main text, Appendix A read)
* Let H be the set of halves of the missing restricted sums. Each missing sum 2h gives a reflection condition 2h - x in A^c for every x in B with x != h.
* By the Combinatorial Nullstellensatz, this condition is equivalent to an identity (X-Y) F_{A^c}(2Y-X) = F_B U + F_H V among the root polynomials.
* The coefficients are compared level by level. This gives a linear recursion M_j x_j = v_j for the states x_j = (c_j, h_j, u_j). The matrix M_j has rank 3 for 4 <= j <= b (Lemma 2.5, an explicit determinant factorisation), so the continuation is unique.
* Levels 1-3 leave three branches. Explicit compatibility residuals at levels 4-6 rule out every branch except two: the AP branch, and X^4+vX at p = 13 (Lemma 2.8, details in Appendix A).
* Once F_B is an AP, A is recovered by the Liu-Qian inverse theorem (FFA 116 (2026), Thm 1.5(ii)). The exceptional branch is recovered directly from the reflection conditions.

## Independent checks by route B (scripts in this folder)
* `check_lemma28.py` is an independent test of the coefficient rigidity (Prop. 2.2 / Lemma 2.8).
  * It builds the residuals straight from the definition: reduce (X-Y)F_{A^c}(2Y-X) mod F_B, then test F_H | G_i. It uses none of the paper's closed formulas or matrices.
  * For every prime 11 <= p <= 53 and every cell b >= 3, 3 <= m <= p-2b-1, it enumerates over F_p all coefficient states up to level max(6,b) that satisfy every row of the identity at those weights. It also checks the claimed rank 3 at each level j >= 4.
  * Result: in every cell the only surviving states are the centred AP state (t != 0, normalised to t = 1) and, only at p = 13, b = m = 4, the states u = (0,0,v,0), that is F_B = X^4+vX. This is exactly Proposition 2.2.
  * Total: 2,034 cells; for example 506 cells at p = 53.
  * Caveat: the script checks the levels at which the paper claims its obstructions appear. It is a computational confirmation for these p, not a proof for all p.
* `brute.cpp` is a direct exhaustive test of Conjecture 4.5 over all critical pairs, with B normalised to contain {0,1}.
  * p = 13, 17, 19: no counterexample. Every critical pair has |A+B| = k+l-1 or A+B = Z_p.
  * At p = 13 the only full-sumset pairs with k+l <= p-1 are the 4 normalised images of E in the cell (7,4).

## What remains uncertain
* We did not re-derive by hand the long rational-function identities in Appendix A (A.4-A.8). Our modular computation reproduces their conclusions for p <= 53.
* The proof for general p relies on those identities, and on the Liu-Qian Theorem 1.5(ii) for the recovery step.
* No Lean formalisation was attempted. A faithful formal proof would be a long project, since the source paper runs to 39 pages.

## Sources not opened
* The open-math-agents PRs (#30548, #27874, #173918, #34533, #182341, #186704): GitHub access was refused in this session.
* Zenodo, the Palomar registry and Semantic Scholar: blocked.

## References
* W. Zhang, H. Li, arXiv:2609.23343v1, Thm 1.1, Prop. 2.2, Prop. 3.1, Lemma 2.8, Appendix A.
* J. Li, H. Long, X. Liang, arXiv:2609.10148v4, Conj. 4.1, 4.5, Prop. 4.4, 4.6.
* H. Li, Y. Li, P. Yuan, arXiv:2609.14544v1 (boundary |A|+|B| = p).
* P. Liu, G. Qian, Finite Fields Appl. 116 (2026) 102867.
