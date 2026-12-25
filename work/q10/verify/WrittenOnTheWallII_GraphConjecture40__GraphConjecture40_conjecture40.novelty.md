# Literature check: WOWII Conjecture 40, partial result for bipartite graphs

Verdict: not refuted (no false statement found), but the unconditional part is superseded by earlier public work that the write-up misses.
Known in the literature: yes for Theorem 4, in a stronger form. The conditional implication (Theorem 2 / Corollary 5) was not found stated in the sources read.

## Prior work that the write-up misses

Repository github.com/Aozaki-AoKo1/wowii-conjecture-40 (Mio, Yu Zhang and AI systems, first commit 3 December 2026,
DOI 10.5281/zenodo.24768385; README and the relevant parts of paper/main.tex read in a clone). It is an unrefereed, AI-assisted manuscript. It states:
- label th:subcubic: the FULL conjecture for every connected graph of maximum degree at most 3, bipartite or not. The short proof was read; no error seen,
  but its cited inputs (Alon-Mubayi-Thomas Theorem 1.5, Edmonds) were not rechecked.
- label th:tau8: the FULL conjecture for every connected bipartite graph with tau = n - f <= 8. Proof (long case analysis) skimmed only, not verified.
- also the full conjecture for bipartite graphs of maximum degree at most 4, and for bipartite graphs with one side of maximum degree at most 3.

Consequences for Theorem 4 of the write-up:
- Case (ii), maximum degree <= 3: superseded by th:subcubic, which has the missing +1.
- Case (i), a side A with a <= 7: keeping B and one vertex of A gives an induced forest, so tau <= a - 1 <= 6 <= 8. Superseded by th:tau8, again with
  the +1 and without the condition k = 1 (in fact for a <= 9).
So, if that manuscript is right, nothing in Theorem 4 is additional, and the "last unit" is not open for these classes. Theorem 4 keeps some value as an
independent, weaker derivation from published theorems.

Other related work:
- github.com/huiyicharlotte/wowii-conjecture40-lean4 (2 December 2026; README read, Lean not built): claims in Lean that every connected bipartite graph has a
  spanning subgraph of maximum degree 2 with 2 tau + 1 edges, and the full conjecture for bipartite tau <= 3.
- L. Rutz, "Induced forests, simple 2-matchings, and path covers in Graffiti.pc Conjecture 40", zenodo.org/records/25596257 (search extracts only). According to the
  extracts it proves a relaxation allowing cycles and the conjecture for special classes (four-regular; five-regular bipartite; bipartite with degree bounds
  5 and 4 on the two sides); it is a partial result, and the general case stays open. The remark in the claim that it "may settle the conjecture" is not supported by them.
- C. Ozols, github.com/cozuya/wowii-conjecture-40, paper/paper.tex, Related work: cites Lavrov-Vandenbussche with an identity between deficiencies. The implication
  "LV conjecture implies 2f >= p + b" is not stated there. It is not in the Aozaki manuscript either (searched for Lavrov, Salia, double Hall, deficiency).
- Barat, Grzesik, Jung, Nagy, arXiv:2310.02909 (Theorem 3.2 as quoted in arXiv:2502.10903): a double Hall graph has disjoint cycles covering X. Relevant and uncited.
- Formal Conjectures main, commit 4a1e2c6d (10 December 2026): six solved variants; the main statement is still `research open`.

## Cited sources checked in full text

- arXiv:2310.05248v1: Conjecture 1, the implication from Conjecture 2 (the double Hall cycle conjecture), and Theorem 5 (maximum degree 3) say what is claimed.
- arXiv:2502.10903v2: Theorem 1.5 (snp, 3 <= |X| <= 7) and the remark that double Hall implies snp for |X| >= 3 say what is claimed.
- No contradiction with a known theorem; searches found no proof of Salia's conjecture, of the LV conjecture or of Conjecture 40.

## Mathematics

Read Lemma 1, Theorem 2, condition (e), Proposition 3 and Theorem 4 line by line; no error found. Own script
/home/user/open-math-swarm/work/q10/scratch/verify/wowii40_lit.py: 400 random connected bipartite graphs with sides 2 to 5; Lemma 1, l >= 2(a-k), l >= 2 tau + 1 and
tau <= a - 1 all held. The author's log check1.log shows 600 graphs without a failed assertion; the rerun of that script had not finished.

## Recommended correction

Cite the Aozaki repository (and Rutz, Huiyi, Barat et al.), say that Theorem 4 is weaker than what is stated there, and present only the conditional link
(LV or Salia implies 2f >= p + b for bipartite graphs) as the content, without calling it new.

## Not opened

Issue 4702 and other GitHub issues (API rate limit), the Zenodo PDFs, the Palomar entry, the WOWII page, MathSciNet, zbMATH.
