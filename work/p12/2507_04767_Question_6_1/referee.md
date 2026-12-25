# Referee report: arXiv:2507.04767v3, Question 6.1

**Result: not refuted.** I found no flaw. The answer "yes" is proved, given the results quoted from the paper.
This is a check by a second AI agent, not a human review or a formal proof.

## Statement
Section 6 of v3 (16 Oct 2026) asks "Is the map AP -> \overline{BM} injective?" and still lists it as open. The
map is the one from Theorem 4.2 followed by the extension of [gamma] -> psi_gamma. The write-up uses the same
definitions, including BM = psi_D Ham(A, dA) and the limit definition for corner markings.

## Steps re-derived
* **Step 0.** The normalized smoothings converge uniformly to the polygon. B is d_C-dense in C (Remark 4.4), and
  d_C dominates the C^0 distance by the proof of Lemma 5.1. The diagonal sequence covers corner markings, as beta
  is 1-Lipschitz. d_H between two sequences with the same limit in the completion tends to 0. Correct.
* **Lemma 1.** The tangent-angle increment between t_i and t_i' lies in [0, 2pi], so k_i is 0 or 1. If k_i = 1, all of
  the turning is inside the edge and beta' = e almost everywhere, which contradicts closedness. Correct.
* **Lemma 2.** If Q_i -> q, the chord is an integral of nearly constant tangents, so p_i -> +-1: excluded. Otherwise the
  limit chord is the polygon's chord and Lemma 1 gives P_i -> P. Sequential convergence to a continuous limit
  gives uniform convergence on compact sets. G_beta is open and dense. Correct.
* **Step 3.** Disjoint compact images stay disjoint under uniform convergence. phi_i lies in Ham(A, dA) and displaces U;
  d_H is left-invariant by the stated path argument, including the boundary condition. Remark 2.9 applies because
  the closure of U is compact in A. No convergence of maps in d_H to a pointwise limit is assumed. Correct.
* **Step 4.** p and P determine the exit tangent, exp(i(phi+theta)). Q -> p(Q) is injective, so finitely many
  bad p remove finitely many Q. S^1\E_1, S^1\E_2 and E_1 ∩ E_2 cover S^1. The parameter is not shifted, so the
  marking is recovered too. Correct.

Quoted and not re-proved: Theorems 3.1, 4.2 and 4.5 (I read their proofs without checking every estimate) and positivity of
displacement energy (Lalonde-McDuff, a standard theorem; not opened).

## Computation
`referee/check.py` is independent code with a different smoothing (parallel body, then the map of Remark 4.4). It uses random
polygons with 3, 4, 5 and 7 corners, two of them marked at a corner, and 150 good points each. The largest errors in Q and P
fall linearly with eps, to about 1e-4 (at most 2.5e-4) at eps = 1e-4. The tangent formula of Step 4 holds to 2e-15. This supports
Lemma 2 and Step 4; it does not test the Hofer-distance step.

## Prior art
No earlier answer found. `cloud/prior.py` returned nothing from GitHub or the local trackers. Five web searches (content, title,
authors) returned only the paper itself and unrelated work; I saw extracts only. A text search for "Hofer" in arXiv:2602.12896 and
arXiv:2607.05986 showed nothing on this question. Not searched, because the hosts are blocked: Zenodo, Palomar registry, Semantic
Scholar (so no citation list). Novelty is therefore not certain.
