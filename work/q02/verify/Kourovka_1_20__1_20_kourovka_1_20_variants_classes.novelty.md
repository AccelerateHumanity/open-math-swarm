# Kourovka 1.20, variant "classes": literature check of the partial claim

Verdict: **not refuted** under the literature lens. The claim is partial and does not settle the target. The sources I could reach show no earlier resolution and no contradiction with a known theorem.

## Read directly
- Kourovka Notebook, arXiv:1401.0300v51, text: 1.20 is in the main list, without a solution mark or comment, and the index lists it among Ershov's unarchived problems.
- Commit 5a4be620 (PR 9192), message: Dedekind, simple, order pq and S_3 only. Matches the claim.
- arXiv:2607.17477v2 (text search): 1.20 does not appear.

## Search extracts only (not read)
- Issue 1910: marked open; its comment announces the cases of PR 9192.
- M. I. Kargapolov, Algebra i Logika Sem. 1 (1962) no. 3, 46-53; G. T. Kozlov, Algebra Logika 9 (1970) no. 2, 167-171; M. A. Taitslin, Algebra i Logika 9 (1970) no. 4, 473-483: elementary theories of subgroup lattices. The extracts mention no definability of normality.
- R. Schmidt, Normal subgroups and lattice isomorphisms of finite groups (1975): images of normal subgroups under projectivities, hence condition (INV).
The write-up cites none of these four; it should.

## Checks of the mathematics
- `partial_finite.lean` recompiled with `--probe`: exit 0, axioms propext, Classical.choice, Quot.sound. `uniform_iff` and `projInv_of_uniform` state exactly part (1).
- `lat.py` rerun for p = 3, 5, 7: lattice sizes 10, 14, 18 for both groups; p non-normal subgroups in one, 0 in the other. Matches.
- Part (2) by hand: L_p has 2p+4 elements, so lattices for different primes are not isomorphic, and automorphisms preserve the p atoms other than Phi. For p, q > k Duplicator wins the k-round game from (L_p,a_1), (L_q,a_1), so no single formula works. Correct.
- Both parts use standard methods (finite structures are described by one formula; Ehrenfeucht-Fraisse games), and the common lattice of the two groups of order p^3 is classical. No novelty should be claimed; the claimant claims none.

## Limits
Not opened: Zenodo, Palomar registry, Schmidt's book, the four papers above, issue 1910 itself (API refused). GitHub issue searches were rate limited. Earlier publication of the partial results cannot be excluded.
