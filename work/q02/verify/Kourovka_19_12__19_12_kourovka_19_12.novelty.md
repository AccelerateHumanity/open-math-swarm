# Kourovka 19.12: literature check

Verdict: not refuted. The claim contradicts no theorem found, and the problem still appears open in
the sources reached. But much of the partial result is already published, and one citation is wrong.

## Prior work the write-up missed (it says the proposers' paper "was not found")

Z. Halasi, A. Maróti, S. Sidki, M. Bezerra, *Conjugacy expansiveness in finite groups*, J. Group
Theory 15 (2012), 485-496, doi 10.1515/jgt-2012-0004; preprint renyi.hu/~maroti/expansive5.pdf.
SEEN ONLY IN SEARCH EXTRACTS (host not reachable here). According to the extracts:

* A finite group is expansive iff it is a direct product of expansive simple or abelian groups.
* PSL(2,q), q >= 4, and Suz(q), q = 2^(2n+1) >= 8, are expansive.
  This is stronger than Corollary 4 (PSL_2(q), q large, no threshold).
* All 138 simple groups then in the GAP Character Table Library, including all sporadic groups, are
  expansive. This covers a large part of the computation in item (2).
* Lemma 3.1 is the matching/Hall criterion, i.e. item (1).
* Conjecture 1.4: every finite simple group is expansive (the origin of Problem 19.12).

Related: S. Skresanov, *Expanders and growth of normal subsets in finite simple groups of Lie type*,
arXiv:2406.12506 (relevant pages read). Theorem 1 and Corollaries 1-2 are expansion statements of the
same kind as Lemma 1, by the same character-ratio method, also combined with Gluck's bound. They
count elements, not classes.

## Citation error

The write-up cites Gluck's paper as J. reine angew. Math. 474 (1996). The reference lists of
arXiv:2406.12506 and arXiv:1904.08070 (both opened) give
D. Gluck, *Sharper character value estimates for groups of Lie type*, J. Algebra 174 (1995), 229-266.
The bound itself is quoted correctly: Proposition 3 of arXiv:2406.12506 states
|chi(x)/chi(1)| <= C/sqrt(q), C universal, for finite simple groups of Lie type, chi != 1, x != 1.
arXiv:1707.03896 attributes it to Gluck, J. Algebra 155 (1993), 221-237. Gluck's papers were not opened.

## Not found in the sources reached

* A proof or counterexample for all finite simple groups. arXiv:1401.0300v51 has no comment at 19.12.
* PSL_3(q) for large q, the bounded-rank Proposition 3, or A_n up to n = 24 as such. The full 2012
  paper and its citing papers could not be read, so this is not evidence of novelty.

## Consistency

* The controls that fail (S4, A4, 2.A5, 3.A6, ...) agree with the 2012 structure theorem: none is a
  direct product of simple and abelian groups.
* lib.out (135 lines), lib2.out (16) and alt.out (20) contain only "ok"; all 26 sporadics are listed.
  The computation was not rerun.
* Sections 3-4 were read through once and no false step was seen. This is not a full proof check.
* The Lean statement matches the Notebook text.

## Required corrections

1. Cite the 2012 paper; mark item (1), the sporadic/library computation and the PSL_2(q) case as known,
   and replace the PSL_2(q) statement by the published one for all q >= 4.
2. Correct the Gluck reference.
3. Cite arXiv:2406.12506 for the mixing method.

## Sources not opened

The 2012 paper (extracts only); Halasi-Maróti-Petényi, *Character expansiveness in finite groups*,
IJGT 2 (2013) 9-17 (extracts only); Gluck's papers; the Kinyon-Urban preprint of September 2026;
Kourovka v52 (the tool served v51); Zenodo; Palomar; Semantic Scholar.
GitHub: cloud/prior.py found only the merged PR 10763 that added the problem; the "19.12" query was
rate limited.
