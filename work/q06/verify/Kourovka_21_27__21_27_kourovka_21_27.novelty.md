# Kourovka 21.27, PSL_n(q) partial result: literature referee report

Verdict: NOT refuted. The sources I could reach show no earlier resolution of the full problem and no earlier explicit
statement of the P_1/P_{n-1} case. The partial result contradicts no theorem I found.

## Read in the paper text (not just search extracts; relevant sections only)
- Burness-Fusari, arXiv:2409.01043v2: Conjecture 5, Theorems D and E, Remark 3.17, Section 3.4. They say what the claim
  attributes to them. Theorem E(ii) excludes exactly H <= P_1, P_{n-1} for n >= 4; Remark 3.17 gives the open ranges
  4<=n<=6 (q bounded) and 7<=n<=32, q<=7481. n=2 and L_3(2) are in Theorem D(i), n=3, q>=3 in E(i). Corollary 2 follows.
- Larsen-Shalev-Tiep, arXiv:2003.12882v2: Theorem 9.3 (tori T_{n-2,2}, T_{n-3,3}; n >= N or n >= 7, q > 7481). Consistent.
- Nielsen, arXiv:2606.17885v2: Theorem 1.4 as quoted. The derivation is right: the (2,n-2)-cyclic class with two coprime
  irreducible factors and determinant 1 is eigenvalue-free. Hypotheses hold for n >= 5, and for n = 4, q >= 4.
- Liao-Wang-Zhang, arXiv:2608.17891v1 (introduction, Section 2.3, word search): claims to complete Thompson's conjecture
  (one class C with C^2 = G). It has no mention of derangements. It does not settle 21.27, since C need not consist of
  derangements for a given action.
- Skimmed and word-searched, not relevant: 2611.41032, 2605.20792, 2006.06502, 2512.19500, 2507.21025, 2408.16064.

## Overlap that should be stated plainly
1. Given Nielsen's Theorem 1.4 (June 2026), the only group in the P_1/P_{n-1} case not covered by a one-line deduction or
   by older work is PSL_4(3). PSL_4(2) = A_8 is already covered by the alternating group theorem (LST; BF Theorem D(i)),
   although BF's Remark 3.17 does not exclude it. Scalars are trivial in PSL. So the contribution is an independent
   elementary proof, PSL_4(3), and the observation that this closes BF's open case; not a new covering theorem in general.
   The write-up mentions Nielsen but not the A_8 point.
2. Lev's papers (LAA 179 (1993) 59-83; "Products of cyclic similarity classes in the groups GL_n(F)", LAA 1994;
   Comm. Algebra 27 (1999)) are close precursors. I saw only search extracts and other papers' quotations of them.
   They could contain parts of the matrix theorem.

## Mathematics
- Re-read the proof (Step 0, Lemmas 1-3, both parities, q = 2, 3): no false step found.
- Recomputed F1-F4 with independent code (work/q06/scratch/verify/k2127_indep.py, explicit class representatives):
  GL_3(2) 6, GL_4(2) 14, GL_5(2) 27 classes all good; GL_2(3) 8 classes good with det B = -1, and with det B = 1 not found
  exactly for two classes (the +-unipotent ones); GL_3(3) 24 classes good for both signs; SL_4(3) 43 classes good.
- The GAP character-table computation on 88 groups was not rerun.

## Not searched
GitHub issues/PRs (rate limit, tried twice), Zenodo, Palomar (blocked), Semantic Scholar and MathSciNet (not available).
The local index of Formal Conjectures pull requests shows only #10769, which adds the problem. Published journal versions
and Lev's papers were not opened. Web searches (ten queries) found no resolution of 21.27.
