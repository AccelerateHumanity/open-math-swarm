# Referee report: arXiv:2501.12378v2, Conjecture 20

**Verdict: not refuted.** I found no false step and no non-routine gap. (AI referee; no formal verification.)

## Statement
Paper, Section 6.4: "The smallest gap for TU_n occurs in homological degree 0 and q-degree 3-n." Verified there for n <= 10 and left open beyond that.
The write-up proves this, with value 2-2cos(pi/(n+2)). The setting (orthonormal 1, X; only merges; all 2^n resolutions) agrees with Proposition 19 and Table 1. "Occurs in" must mean "is attained in": the same value always occurs in bidegree (1, 3-n) too, as the write-up says.

## Steps re-derived by hand
- Reduction to k=0; s=1; s>=2 with k>=2. Every d_k with 0<=k<=r-1 is covered; r<=1 is explicit.
- Lemmas 1 and 2, case (A) including blocked hops and N=2, and the eigenvector.
- Lemma 3: splitting of the diagonal over walls, the move count, the blocked-side term. The full coefficient identity was tested by computer (below), not re-expanded by hand.
- Lemma 4 and case (B), including the factor (a-1)/2 >= (a-1)/a.
- Lemma 5: index shift, formula for R_q, even/odd reduction, n=3; for n>=5 all c_i, the closed form Phi_n, the maximum principle on integer and half-integer grids, every term of the odd bound, and the constants 0.838+0.155<1 and 124>64.
- Proposition 6 and case (C'): the counting that forces a contact or a gap with a single X, the injection of markings, and the inequalities for mu and eps.

## Own computations (`referee/ref.py`, shares no code with the claimant's scripts)
- Full spectra for n=1..7: minimum equals 2-2cos(pi/(n+2)), attained exactly in (0,3-n) and (1,3-n). The rule of Lemma 1 equals |Delta| in every sector.
- Lemma 3 with random signed h and G: 1800 words, including all 1_a X_b with a,b<=10; error < 1e-12.
- Lemma 5 from its definition, all blocks with K<=70: smallest ratio 2.50 (needed 2).
- n=4 identities of Lemma 5 to high precision; n=5: -5.612 against 21.64; n=6: -13.615 against 65.19.
- Case (B), Proposition 6 and case (C')(ii) on random words with N<=17: no violation beyond rounding.

## Prior art
Five web searches found no proof; an open-problem page (seen only as an extract) lists the statement as open. The local trackers have no entry.
Not searched: most GitHub issue queries (rate limit; one of three phrasings was answered, with no hit), Zenodo, the Palomar registry, citation data. Novelty is therefore likely but not certain.
