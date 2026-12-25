# Referee report: Kourovka 17.41(a), partial result (lens: correctness)

**Verdict: not refuted, as a partial and conditional claim.** It does not prove `kourovka_17_41a`, and does not say it does.

## Steps checked
1. **Formal statement.** Matches the source; `S.map (conj x)` is xSx^-1, repeats allowed. No flaw found.
2. **Step 1 (regular orbits).** If tau in Omega^6 is regular, (tau,w) and (tau,w') in one orbit force g = 1, w = w'.
   So there are >= |Omega| = |L : L n T| >= 5 regular orbits on 7-tuples (T does not contain L; a nonabelian simple
   group has no proper subgroup of index <= 4). Correct. Own script (work/q02/scratch/verify/k17_41_reg.py) confirms
   Reg(k+1) >= |Omega| for k >= base size in 7 actions of A5, S5, A6, S6, S8. It also gives base 5 for (S8, S4 wr S2).
3. **Reduction (Vdovin, arXiv:1011.4341v4, Theorem 1).** Read statement and proof. Hypothesis is as quoted:
   Base_T(TL) <= k and Reg_T(TL,k) >= 5 for all solvable T <= Aut_G(L). This is the corrected version (Baykalov notes
   the journal statement was wrong), so v4 is the one to cite. I looked for a gap in passing to F*(G)S and in using
   Lemma 8, which needs the bounds in A = Aut_G(L), not TL. None found: Aut_{F*S}(L) <= Aut_G(L), and regular orbits
   of TL on (TL/T)^k stay regular and distinct for A on (A/T)^k. The results that proof cites (Seress etc.) were not rechecked.
4. **Exceptional socle.** arXiv:2511.08705v4, Theorem 7.1: every 6-tuple of core-free subgroups is regular;
   covers 2F4(2)' (Prop. 10.3). In TL, T lies in a maximal subgroup not containing L, so the older conjugate-case
   theorem of Burness-Liebeck-Shalev also suffices.
5. **Other socles.** Linear: arXiv:2408.08510 Theorem 1.1, any almost simple group. Unitary/symplectic: the claim cites
   the IJAC paper unread. I read the statements in Baykalov's thesis version, arXiv:1703.00124v2: its Main Theorem gives
   Reg_S(G,5) >= 5 for every almost simple G with socle PSL_n, PSU_n or PSp_n(q)' and solvable S. The one place a hole
   was plausible, graph-field automorphisms of Sp4(2^f), is covered by its Theorem C2. The thesis also states the
   alternating (Thm 1.14), sporadic (Thm 1.19, base <= 3) and exceptional (Thm 1.17, base <= 6) results as used.
6. **Coverage.** With the low-rank isomorphisms, and Omega_{2m+1}(q) = Sp_{2m}(q) for q even, only PΩ_{2m+1}(q)
   (m>=3, q odd) and PΩ^±_{2m}(q) (m>=4) are left. Correct.
7. **Step 3.** S lies in a maximal solvable S0, whose core is a solvable normal subgroup, hence trivial. Correct.
8. **"What remains".** Theorem 3(iii) gives <= 4 for non-subspace overgroups in orthogonal groups (the exception is
   U6(2).2), so only T with all maximal overgroups subspace subgroups remain. Correct.

## Caveats
- An assembly of published theorems, conditional on them; their long proofs were not re-verified by me.
- Consequence implicit in the literature; it should not be presented as progress on the open orthogonal case.
- The third Baykalov paper (orthogonal groups) was found only described as in preparation.
- PR #4 of the lean4human repository: read its README and diff declarations (not built); partial lemmas only, as claimed.

## Sources
Read (relevant parts): arXiv 1011.4341v4, 2511.08705v4, 2408.08510v2, 1703.00124v2, 2611.32149v1, 1401.0300v51.
Search extracts only: Burness-Liebeck-Shalev 2009; Baykalov IJAC 2025. Not opened: Baikalov 2017, Burness 2023,
author's site, Zenodo, Palomar registry. No GitHub issue/PR search was run by me.
