# Kourovka 1.40 - literature check of the partial claim

Verdict: not refuted. The partial result is already public and must be credited. The sources reached show no resolution of the full problem.

## Earlier public source for the same result
github.com/lefttosolve2/open-math-agents (cloned and read, nothing built or run):
- File reductions/Kourovka.1.40.kourovka_1_40.R2.H1.R1.lean, credited there to @witeg4, PR #30993, commits of 28 Nov 2026
  (a073bec, 94a565b; the file is on the main branch).
- `locally_nilpotent_intersection`: H, K normal Engel, H ⊔ K = ⊤, every f.g. subgroup of H ⊓ K nilpotent => G Engel.
  This is exactly the claim's Proposition.
- `three_fg` and `main`: reduction to G = <h,k,z>, z in H ⊓ K, with H ⊓ K not nilpotent, and also H, K, H ⊓ K finitely generated.
  Since H ⊓ K is then f.g., non-nilpotent means not locally nilpotent, so this is stronger than the claim's Reduction.
- The files R2.H1.R2 and R2.H1.R1.H1.R1 there reduce further (centerless intersection, maximal quotients).
- No `sorry` in the three files read; I did not compile them.
The claim says "probably known, no novelty claimed", so this is a missing citation, not an error. It should not be presented as a new partial result.

## Status of the full problem
- Kourovka Notebook arXiv:1401.0300v51 (30 Nov 2026), read in the text: 1.40 is in the open part with no star, no AI mark and no comment.
  Some search summaries said v47 answers 1.40 "Yes (G. Cat, 2026)"; in v51 that comment belongs to 15.26, not 1.40.
- arXiv:2607.17477 (On Some Problems from the Kourovka Notebook): treats other problems, not 1.40.
- About ten web searches (English and Russian) found no resolution. 555tery/quandle-orbit-series lists 1.40 as open (issue 74, no proof).
- formal-conjectures issue 1915 and PR 4639 (bodies partly read through GitHub search): statement only; 1915 is closed by the formalization.

## Consistency with known theorems
- No contradiction found. Bludov's products of two left Engel elements that are not Engel concern elements, not normal Engel subgroups.
- Abdollahi, Engel Elements in Groups, arXiv:1002.0309 (sections read by keyword): Hirsch-Plotkin and Golod's groups are as the claim uses them.
- I reread the proof (both lemmas, proposition, reduction) and the commutator convention: no error found.

## Not opened
Zenodo, Palomar, lefttosolve.com, solveopenproblems.com, qedmarket.com (extracts only), Bludov's original, Robinson's books. GitHub search was
rate limited, so other open-math-agents pull requests on 1.40 were not all read.
