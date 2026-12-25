# Correctness check: Kourovka 21.27, partial result for PSL_n(q)
Verdict: NOT refuted. The partial claim holds; the formal statement itself stays open, as the claim says.

## Proof, step by step (re-derived by hand)
- Step 0: conjugation to nonzero leading minors, block LU, B = L diag(B_i), C = diag(C_i) U: correct.
- Lemma 1: |T|, trace formula, equation (*), points at infinity, degenerate and repeated-root cases (also char 2): correct.
- Lemma 2: count of cubics, injectivity of w -> phi adj(x-M) w, similarity of I + rank one by determinant: correct.
- Lemma 3 (a), (b): correct for n >= 5. Case rank(A-l) <= 1, the split into 3 + even, and det B = 1 bookkeeping: correct.
- q = 2, 3 assembly from F1-F4: correct. Corollary 1 (points, hyperplanes, smaller H): correct.
- Corollary 2 follows from BF Theorems D and E as stated in arXiv:2409.01043v2; Remark 3.17 says what is claimed.
- Nielsen Theorem 1.4 (arXiv:2606.17885v2) is quoted correctly and gives the n >= 5, and n = 4 with q >= 4, non-scalar cases.

## Independent computation (own code: work/q06/scratch/verify/k2127/a.py, b.g)
- F1-F4 confirmed: 6, 14, 27 classes for GL_3,4,5(2); 24 for GL_3(3) with det B = 1 and -1; 8 for GL_2(3), det B = -1 always works,
  det B = 1 fails (exhaustive) exactly for +-unipotent; 43 classes for SL_4(3).
- Lemma 1 exhaustive (all s, d, t and every allowed u) for q = 4,5,7,8,9,11,13: no failure. Lemma 2 for q = 4,5,7,9: fine.
- Lemma 3 carried out on every class with the rank hypothesis for (q,n) = (4,5),(5,5),(2,5),(3,5),(2,6),(3,6): fine.
- Character tables: recomputed through permutation characters in all 88 groups, 790 actions (group, maximal subgroup, distinct
  permutation character), no exception. Same library (CTblLib), so its data were not checked independently.

## Remark on the cited source (not a flaw of the claim)
The printed proof of BF Theorem E for H of type Sp_n(q) uses z^(q^2-1) = (J_{n-3}, J_1^3); for n = 4 this is the identity, so the
argument is incomplete there. An eigenvalue check (similitude multiplier) repairs it for q >= 4 (it would need lambda^2 = 1); for q = 3
that element may lie in H, but L4(3) is covered by the character-table computation (8 maximal subgroups, no exception), and
L4(2) = A8 by Theorem D. So Corollary 2 is unaffected. The rest of BF's proof was read, not verified in full
(it relies on Guralnick et al., Lev, Malle-Saxl-Weigel and Magma).

## Not done
No literature search on earlier results (outside this lens). No Lean proof exists.
