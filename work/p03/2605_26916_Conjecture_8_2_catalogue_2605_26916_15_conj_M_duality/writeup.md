# Conjecture 8.2 of arXiv:2605.26916 (duality of the transmuted M-triangle)

**Verdict: already solved.** No priority is claimed here.

## Statement
C. A. Athanasiadis, F. Chapoton, *Polytopes and posets associated to preorders*, arXiv:2605.26916v1, Conjecture 8.2.
For a preorder tau on an n-element set E, let P = P_tau be the lattice points a >= 0 with sum_{e in I} a_e <= |I| for
all order ideals I, ordered coordinatewise and graded by |a|. Let M_P(x,y) = sum_{a<=b} mu(a,b) x^|a| y^|b| and
Mbar(x,y) = M((1-y)/(1-xy), 1-xy). Then (xy)^n Mbar_P(1/x,1/y) = Mbar_P(y,x) for every tau.

## Prior proofs (both read in full)
1. "Principia Math In Progress", *Duality for transmuted preorder M-triangles* (MathDB 374967), dated 18 September 2026,
   public in https://github.com/PrincipiaMathOrg/math-solutions/blob/47371706c400c79d06e3fb62190fcf6f7a725c85/site-backup/mathdb-374967/mathdb-374967-solution.tex
   (commit of 27 October 2026). It uses Stanley reciprocity for a cone whose interior lattice points are a translate of
   all its lattice points, and Postnikov's lattice point formula. We checked the Moebius computation, the translation
   vector, the formula for the series G and the final substitutions, and found no gap. Its cited theorems were not
   re-proved.
2. The repository 1337isnot1337/solved-conjectures, issue 425 (the issue page could not be opened), commit
   d676ae52308b71d65beac020fb2a1a591a9e6d34, `results/athanasiadis-chapoton-transmuted-m/PROOF.md`, November 2026. It uses
   weighted Ehrhart reciprocity averaged over geometric variables. That repository later credited proof 1 with priority.

Neither file claims a Lean verification.

## A shorter elementary proof (a remark, using neither Ehrhart theory nor Postnikov's formula)
Write s(b) for the number of nonzero coordinates. P is a down-set of N^E, so intervals are products of chains, and

  Mbar_P(x,y) = sum_{b in P} (1-y)^{|b|-s(b)} (y(x-1))^{s(b)}.

With A = 1-x and B = x(y-1), so that xy = 1-A+B, the conjecture becomes

  (*)  sum_{b in P} (1-A+B)^{n-|b|} B^{|b|-s(b)} A^{s(b)} = sum_{b in P} A^{|b|-s(b)} B^{s(b)}.

**Lemma.** For a in P, sum over {e : a+1_e in P} of (1-a_e) equals n-|a|.
Proof. a+1_e is not in P exactly when e lies in a tight ideal I (one with a(I) = |I|). Both a(I) and |I| are modular and
a is in P, so unions of tight ideals are tight. Let T be the largest one (possibly empty). The sum is
sum_{e not in T} (1-a_e) = (n-|T|) - (|a|-|T|) = n-|a|. QED

**Proof of (*).** Put D = B-A and q = A+tD. Let h(k) = (1+tD)^k, g(0) = 1, g(1) = B-tD, and g(k) = AB q^{k-2} for k >= 2.
Then h(k)' = D k h(k-1), g(0)' = 0, and g(k+1)' = D(k-1) g(k) for k >= 0. Let
F(t) = sum_{b in P} h(n-|b|) prod_e g(b_e). Differentiate, and in the terms where g(b_e) is differentiated put a = b-1_e,
which is again in P. This gives

  F'(t) = D sum_{a in P, |a|<n} h(n-1-|a|) prod_e g(a_e) [ (n-|a|) - sum_{e : a+1_e in P} (1-a_e) ] = 0

by the Lemma (for |a| = n there are no terms). So F(0) = F(1). At t=0, h = 1 and g(k) = A^{k-1}B for k >= 1. At t=1,
h(k) = (1+B-A)^k and g(k) = B^{k-1}A for k >= 1. This is (*). QED

## Checks
`check.py` (exact arithmetic) reproduces the two printed matrices of Example 8.3 (92 points, 18 maximal). It verifies the
conjecture and the Lemma for all 389 labelled preorders with 1 <= n <= 4, computing the Moebius function from its
recursion. It also verifies the Lemma for 60 random preorders with n=5 and 8 with n=6.

## Not opened or not searched
Zenodo record 24235777 (host blocked; a search extract says it lists 8.2 as open), the GitHub issue pages 156 and 425,
MathDB, the Palomar registry and Semantic Scholar. Several GitHub phrase searches were rate-limited.
