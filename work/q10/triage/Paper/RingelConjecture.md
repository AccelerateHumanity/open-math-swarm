# Paper/RingelConjecture.lean: RingelConjecture.ringel_conjecture

Verdict: no_progress on the statement. The only non-trivial finding is about prior art: two preprints
claim a full proof, and a step they both use is false as stated.

## Formal statement
For V finite, T : SimpleGraph V a tree, T.edgeSet.ncard = n, there is
f : Fin (2n+1) -> (V embeds in Fin (2n+1)) such that the edge sets of T.map (f i) are pairwise disjoint and
the supremum of the T.map (f i) is the complete graph.
This is faithful: IsTree gives |V| = n+1, the edge counts agree (n(2n+1)), and n = 0 is trivially true.
No formalization flaw was found.

## Known results
- True for all sufficiently large n (Montgomery-Pokrovskiy-Sudakov, arXiv:2001.02665; Keevash-Staden, arXiv:2004.09947);
  no explicit threshold was seen.
- True for trees on at most 35 vertices, by graceful labelings (Fang, arXiv:1003.3045, Theorem 1, a computation).
- github.com/walidelkersh/Ringel (commit 7fc71bb) formalizes the large-n theorem only, and its README says Cases A and B
  are unfinished.

## Preprints claiming the full statement
- E. K. Gnang, arXiv:2202.03178v3: every tree is graceful.
- P. Chalise, A. Clark, E. K. Gnang, arXiv:2409.01981v2: every tree on n edges decomposes K_{2nx+1} for all x >= 1
  (Corollary 1.2; x = 1 is exactly the target).
Both rest on a "Composition Lemma" (Lemma 25, resp. Lemma 4.3) proved by the same method.

### The false step (2409.01981v2, pp. 15-16; same step in 2202.03178v3, p. 27)
R is written as v * sum_s Q^[s], with s ranging over the summands of the multibinomial expansion other than P_g. The paper then says
that on Phi(ge) the values of R "cannot be distinguished" from those of
R_Q = sum_s sum_{sigma in Phi(ge)} v_sigma Q^[s](sigma) L_sigma(x_Q^[s]),
where L_sigma(x_Q^[s]) keeps only the Lagrange factors of the variables that occur in Q^[s].
At a lattice point h, the restricted factor equals 1 for EVERY sigma in Phi(ge) that agrees with h on those variables,
not only for sigma = h. So the s-term of R_Q at h is a sum of v_sigma Q^[s](sigma) over that whole class, and in general
this is not v_h Q^[s](h).

Explicit instance: n = 4, g = (0,0,1,1), ge = (0,0,0,0), L_g = {2,3}, expansion factor by factor as in (4.4), (4.5).
At sigma = (0,1,2,3): R = 149299200, R_Q = 168350400. The values differ at all 6 points of Phi(ge).
For 2202.03178v3 the corresponding identity fails for f = (0,0,1,2), (0,0,0,2), (0,0,1,2,3), (0,0,0,0,3), (0,0,1,2,2).
In some other small cases it happens to hold, for example g = (0,0,0,1).

The contradiction is drawn from the symmetry of R_Q ((4.9)), which is deduced from this step, so the written proof does
not establish the lemma. The justification given for the step does not use the hypothesis P_g = 0, which is why instances
with P_g nonzero are a fair test of it. A second gap: (4.9) asserts invariance of the polynomial R_Q, but the argument
offered only concerns values on Phi(ge).

What this does NOT show: the Composition Lemma itself is not refuted, and neither is the conjecture. A repair is not
excluded. Under the hypothesis P_g = 0 the step cannot be tested on examples, because an example would be a tree
without the labeling. No published criticism of these papers, and no published acceptance, was found.

## Checks
Scripts in work/q10/scratch/Paper_RingelConjecture: chalise_step.py and gnang_step.py (exact integers; they assert the
decomposition of P_ge into P_g and R at every tested point), crosscheck.py (separate code for the instance
above, explicit Lagrange factors in rational arithmetic, same two numbers).

## Sources not opened
Zenodo and the Palomar registry are blocked here; GitHub issue/PR search was mostly rate limited, so it is incomplete.
Keevash-Staden was seen only in search extracts.
