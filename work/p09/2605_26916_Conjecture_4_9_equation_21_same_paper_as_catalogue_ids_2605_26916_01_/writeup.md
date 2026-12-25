# Athanasiadis-Chapoton, Conjecture 4.9 (q-zeta value at [-1]_q): already solved

Source: C. A. Athanasiadis, F. Chapoton, "Polytopes and posets associated to preorders", arXiv:2605.26916v1, Conjecture 4.9, eq. (21).

Statement (compared with the paper; the brief was accurate): for every preorder tau of size n,
Z_q(P_tau, [-1]_q) = (-1)^n sum_{a in Max(P_tau)} q^(-cov(a)), with [-1]_q = -1/q.

Verdict: **already solved (true)**. We claim nothing new.

## Who settled it

1. "q-zeta reciprocity for preorder lattice-point posets (MathDB 374960)", author line "Principia Math In Progress", dated
   18 September 2026 in the file, public in the GitHub repository `PrincipiaMathOrg/math-solutions` since commit 34b8b15
   (26 October 2026): `site-backup/mathdb-374960/mathdb-374960-solution.tex`. Complete proof of (21). It states that it was
   reviewed by the authoring agent only.
2. A second written proof, in `1337isnot1337/solved-conjectures`, `results/athanasiadis-chapoton-q-zeta/PROOF.md` at commit d676ae52
   (26 November 2026). That repository later withdrew it from its list, crediting item 1 as the earlier proof.

We found no Lean formalization of either.

## The argument of item 1 (checked by us line by line)

Write x(A) = sum of x_e over A, p = 1/q, U and D for upward and downward closure.

1. Max(P_tau) = {a in P_tau : |a| = n} and cov(a) = |supp a| (integral transportation; P_tau is a down-set of N^E).
2. Postnikov's formula (Theorem 2.1 and Lemma 4.1 of the paper): F(y) = sum_{a in P_tau} prod_e binom(y_e+a_e-1, a_e) counts, for y in
   N^E, the integer points of Q'(y) = {x >= 0 : x(J) <= y(J) for all filters J of tau}.
3. Support lemma: N(S) := #{b in N^E : b(J) <= |J cap S| - 1 for all nonempty filters J} equals #{a in Max(P_tau) : supp a in S}.
   Apply Theorem 2.1 to the Minkowski sum over e of the simplices on S cap U(e), plus a universal summand with coefficient 0: its integer points
   are the maximal a supported in S, every factor of the formula is 1, and the draconian vectors are exactly the b counted by N(S).
   If some S cap U(e) is empty, both sides are 0.
4. Ehrhart reciprocity for Q'(1+1_S), then the shift x = 1 + b: F(-1-1_S) = (-1)^n N(S).
5. Grouping multichains by their top element gives Z_q(P,[m]_q) = sum_a prod_e q^(a_e) [m+a_e-2 choose a_e]_q, polynomial in [m]_q over Q(q).
   At q^m = 1/q the factor is 1, -(1+p), p, 0 for a_e = 0, 1, 2, >= 3, which equals (1-p) binom(a_e-2,a_e) + p binom(a_e-3,a_e).
6. Expanding, Z_q(P,[-1]_q) = sum_S p^|S| (1-p)^(n-|S|) F(-1-1_S) = (-1)^n sum_{a in Max} sum_{S contains supp a} p^|S| (1-p)^(n-|S|)
   = (-1)^n sum_{a in Max} p^|supp a|, which is (21).

We re-derived every step and found no gap. The inputs are Postnikov's theorem and Ehrhart-Macdonald reciprocity.

## What we checked by computer

`check_proof.py` (our code, exact arithmetic), no failure:
- all 34 labelled preorders with n <= 3: (21) at q = 2 straight from the definition, by summing over multichains and interpolating in [m]_q;
- all 389 labelled preorders with n <= 4 and 12 random ones with n = 5: step 1 (|a| = n), the support lemma and step 4 for every S,
  and the final identity at 1/q = 2, 3, 5.

## Not checked

- Zenodo, the Palomar registry and Semantic Scholar could not be opened, and most GitHub text searches were rate limited, so a still earlier
  proof is not excluded. We did not open the anonymous Zenodo record 24235777.
- The 18 September date is the file's own; the Git history shows the file only from 26 October 2026.
- The scout's lemma on h_j of the matroids M_B in all degrees was neither needed nor proved here.

## References

- arXiv:2605.26916v1
- https://github.com/PrincipiaMathOrg/math-solutions/blob/47371706c400c79d06e3fb62190fcf6f7a725c85/site-backup/mathdb-374960/mathdb-374960-solution.tex
- https://github.com/1337isnot1337/solved-conjectures/blob/d676ae52308b71d65beac020fb2a1a591a9e6d34/results/athanasiadis-chapoton-q-zeta/PROOF.md
