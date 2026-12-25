# Referee report: Conjecture 1.5 of arXiv:2611.17236

**Verdict: not refuted.** I found no false step. The proof is conditional on lemmas of the preprint (v1), as the write-up says.

## Statement
- Matches (1.18)-(1.19) with `log Y_N` read as `Y_N`. With the `log` kept, the left side would be of order log log N, so it is a misprint.
- Scope: the abstract says "analytic", but the text introducing the model says "smooth 1-periodic" plus Assumption 1.1. The write-up is worded for real analytic `f`. Its own steps never use analyticity, and the quoted lemmas are proved for smooth `f`, so it holds verbatim for smooth `f`. The wording in the write-up should be changed (`draft.lean` already says smooth).

## Steps re-derived
- Section 2: the law given `Z_N=n`, the scaling `theta=L/tau_{n+1}`, and `kappa=O_P(n^{-1/2})`.
- Lemma 1: slope, both one-sided bounds, comparison with the gauge `g`, and extension by concavity. Lemma 6.3 is stated uniformly over all such curves, so environment-dependent curves are allowed.
- Lemmas 2-4: block increments, KMT errors, window arithmetic in the three blocks, parameter ranges of Lemma 6.3 and Claim 6.10, and absorption of `n^{-q}`.
- Section 4: mesh, barrier and endpoint bounds.
- Section 5: rebinning and labelling, (g1)-(g5), change of measure (sign of `D`), the pigeonhole (5.2), near, far and intermediate pairs, both ranges of `l`, and independence of `C'` from `C_0`.

## Quoted lemmas
I compared Lemmas 3.2, 3.3, 4.10, 4.11, 6.3, Propositions 5.1, 6.1 and Claim 6.10 with v1: they are quoted correctly. I read their proofs in v1. I also opened Theorem 3.3 of Mallein-Milos (arXiv:1507.08835) and Theorem 10.2, Definition 11.5, Lemmas 11.6, 12.2-12.6 of Kriechbaum (arXiv:2205.11643); the statements fit the use made of them. I did not re-prove these results or the adaptations "with modifications" in v1. This is the main remaining risk, and Theorem 1.2 of the paper shares it.

## Computation
`referee/barrier_check.py` (own code, sigma=1.5, n=100,400,1600, 16 samples each) samples the conditioned points directly and also uses the coupling. The log-ratio stays bounded (largest absolute value 2.06, no growth in n) while the log-probability goes from about -3.6 to about -7.5. The author's `check_scaling.py` was rerun and gives the stated figures (largest absolute value 2.87). This is a plausibility check, not evidence for the log log coefficient.

## Prior art
- No earlier proof of Conjecture 1.5 found.
- **Missing from the write-up:** Z. Lu, arXiv:2609.13331v2, claims Conjecture 1.6 (permutation model), also by conditioning on the number of cycles and a random-wall barrier. It treats integer frequencies and `log|1-e(u)|`, not the stationary field with general `f`, so it does not state or directly imply Conjecture 1.5. It should be cited. I read its introduction and Section 7 only.
- `open-math-agents` (local clone): the statement file and the reduction file for this paper concern Conjecture 1.6 only.
- Not searchable: Zenodo, Palomar, Semantic Scholar; some GitHub searches were rate limited. H. Gu's Duke dissertation was seen only as a search extract.

## Lean
`draft.lean` compiles; the only warning is the declared `sorry` in `solution`. There is no formal proof of the conjecture.
