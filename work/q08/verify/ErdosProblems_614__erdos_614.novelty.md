# Referee report (literature lens): Erdos614.erdos_614

**Verdict.** Not refuted: no false statement found, and no known theorem is contradicted. But the partial result is ALREADY PUBLIC in stronger form,
and the claim's "prior work" paragraph is materially incomplete. It must not be presented as a contribution beyond an independent re-derivation.

## Earlier work that contains the claim
Read as files (git clones in /root/lab/repos/p614):
- github.com/Caleshu/math-conjectures, commit 72d7d59d, ResearchNotes/Erdos614 (dated 2026-11-29 by the tunaovul repo): f(n,k)=(n-k-1)(n+k-2)/2 for EVERY k>=2, k+2<=n<=2k,
  with equality cases; analytic for k>=294, integer checks below; for k>=660 values up to n=ceil(5k/2). (n-k-1)(n+k-2)/2 = dk+C(d,2) with d=n-k-1.
  Unrefereed; the author claims a Lean proof only for 2n<=3k+2 (not rebuilt here).
- github.com/tunaovul/erdos614-certified-values, commit ce6afc17 (README, PROOF_ALL_K.md section 13): second proof for every k>=2, and f(2k+1,k)=(3k^2-k)/2-1
  for every k>=2, i.e. exactly formula minus 1, with computer base cases k<=7. Unrefereed, AI-refereed, no Lean.
- github.com/yspennstate/erdos614 (Shmalo, also Zenodo 25072443): small values and fixed k; only its citations were read.
Seen only as search extracts or cited in the repos above:
- Yi Yu, Zenodo 10.5281/zenodo.24732919 (2026-12-01), "Join Bound Is Exact for k+2<=n<=2k and Sufficiently Large k": exactly part (c), with an explicit threshold
  (296099 according to tunaovul), and part (b) at n=2k+1 with the same graph (K_{k+1} joined by an edge to C_k).
- B. L. Koch, Zenodo 24507081 / 24694560 (k>=1022); Henriksson, Zenodo 24988474 (k>=2^16).
- Erdos, Reid, Schelp, Staton, Sizes of graphs with induced subgraphs of large maximum degree, Discrete Math. 158 (1996) 283-286: the construction in (a),
  the conjecture that it is exact, and a proof for n-k small. Pikhurko, Thomason, Disjoint subgraphs of large maximum degree, Discrete Math. 248 (2002) 125-141:
  according to tunaovul, formula for n<=k+2+(3k-2)/8 and its failure for n>=2k+3.
- Complement reformulation: Tang and Ma (erdosproblems forum, 2026-01-07); teorth/erdosproblems issue 599 (k=2 and C_4).

## Consistency checks
- The formula, and formula-1 at n=2k+1, agree with the table in the tunaovul README for k=4..7 (all entries with n<=2k+1; checked by script).
- The full problem (all n,k) is still called open in the sources read. The k=2 / ex(n,C_4) remark agrees with them.
- PR 285936: description read through the GitHub API; the claim describes it correctly. Files and reviews not read.
- I also read the proof of (b) and (c) step by step (core, padding, contraction, count) and found no gap. No separate computation was done for it.

## Corrections required in the write-up
1. Cite the works above; "Relation to earlier work" names only the Open Math Agents PR.
2. "Suggests, but does not prove, that (c) holds for every k>=2": proofs for every k>=2 are claimed publicly (unrefereed).
3. The non-explicit k0 is weaker than the public explicit thresholds.

## Could not open
erdosproblems.com, Zenodo records, Palomar, Goldbach entry (clone timed out; issue 7809 and PR 7648 seen as extracts), [FRS97], ERSS 1996 and Pikhurko-Thomason full texts,
erdosproblemaday.com submission 49pmyv (extract only). Part of the GitHub issue search was rate limited.
