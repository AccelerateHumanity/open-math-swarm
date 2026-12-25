# Referee report (literature lens): Green78.green_78.variants.strong_breuillard_green, partial claim

**Verdict: refuted = true, for the prior-art statement only.** I found no error in the two propositions.
The prior-art paragraph misstates a cited source and misses the closest published result.

## The flaw
The claim says "Machado's v5 (29 Oct 2026) still lists sharp error ... as open for small sets". The write-up
says it "says that an error of the expected order remains open".

1. arXiv:2401.14062v5, introduction, says: "An error bound of this order remains open **in the present
   argument**." That is a limit of that paper's method, not a statement that the problem is open. The same
   introduction refers to the follow-up [35] = arXiv:2504.00895 for the asymmetric problem.
2. That follow-up claims the error of the right order. S. Machado, *Asymmetric stability of the
   Brunn-Minkowski inequality in compact Lie groups*, arXiv:2504.00895v1 (1 Apr 2025), Theorem 1.2: for G
   compact simple, tau <= mu(A)/mu(B) <= 1/tau, there is C with
   mu(AB)^{1/d'} >= (1 - C mu(A)^{2/d'}) (mu(A)^{1/d'} + mu(B)^{1/d'}),
   described there as sharp up to the constant C.
   For SO(3), d' = 2 and A = B, this gives (my deduction) mu(A^2) >= 4 mu(A)(1 - 2C mu(A)) when C mu(A) <= 1.
   This is the conjectured inequality 4 mu(A)(1 - mu(A)) with an unspecified constant in place of 1.
   It holds for every compact A, with no invariance or connectedness hypothesis; open A follow by inner
   regularity.

This is the strongest known result towards the target that I found, and the write-up does not mention it.
I read the abstract and introduction of 2504.00895, not its proof. Machado's later v5 does not cite it as
having settled the error term, so its status should be reported as "claimed in a preprint".

Not affected: the exact inequality is still open there. 2504.00895 says "the minimizers for the quantity
mu(AB) remain unknown", and 2401.14062v5 Section 5.1 keeps the minimiser statement as Conjecture 5.1.

**Suggested correction:** "Machado (arXiv:2504.00895v1, Theorem 1.2) claims mu(A^2) >= 4mu(A)(1 - C mu(A)) in
effect, the right order with an unspecified constant; the sharp constant and the exact minimisers remain open."

## What holds
- Nothing found resolves the target, and nothing contradicts the two special cases.
- JTZ23 (arXiv:2304.09619v1) states the conjecture as 1.3 and 3.7. Section 3 only computes the model example
  (Prop. 3.6: equality for {angle(u,gu) < theta}); it proves no lower bound for T-invariant sets.
- The remark on the equality clause is right: the printed radius arccos(1-mu) gives measure mu/2, and
  arccos(1-2mu) is correct. The misprint occurs in both 1.3 and 3.7. Nw is also an equality case. The general
  Conjecture 3.13 of the same paper has no such radius; it says "a conjugate of pi^{-1}(B_r)", which Nw is not.
- I re-derived Propositions 1 and 2 by hand (interval description of A^2, the identity with 8xz, the bound
  |W| <= cap(max(0,alpha-theta)), the three cases) and found no gap.
- formal-conjectures main (local clone) still marks the variant `research open`. No local pr/* branch
  touches 78.lean.

## Searches
Seven WebSearch queries: the inequality itself, "Strong Breuillard-Green" proved/disproved, exact minimisers,
minimal measure doubling, sphere/isoperimetric version, Machado follow-ups, and Green 78 with Lean or AI.
Only the papers above were relevant. One search summary suggested that JTZ23 proves the strong conjecture; the
paper itself shows this is wrong, since it is stated there only as a conjecture.
I found no earlier statement of the two special cases.

Read from the text: 2304.09619v1 (introduction, Section 3), 2401.14062v5 (introduction, Section 5),
2504.00895v1 (abstract, introduction).

Not opened: formal-conjectures issue 1733 and GitHub issue/PR search (rate limited), Zenodo, Palomar
(blocked), Green's current problem-list PDF. The sources I could reach show no earlier resolution.
