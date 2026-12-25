# Referee report (literature): `Arxiv.«1311.1679».sonar_sequence_conjecture`, partial claim

Verdict: **not refuted**, with one citation to correct. The sources I could reach show no resolution of the conjecture, and no contradiction with a known theorem. The partial results overlap known work (below) and must not be presented as new.

## Status of the problem
- arXiv:1311.1679v1 (read through paper.py): Section 4, Problem 1 asks whether G(m) >= m for every positive m and conjectures yes. It lists only G(p) >= p+1 and G(q-1) >= q.
- Several searches, including one extended search aimed at 2023-2026, returned no proof or disproof.
- formal-conjectures: git log shows only the formalization (#10302, issue #10301). prior.py found no solution.

## Consistency with known theorems
- Erdos-Graham-Ruzsa-Taylor, Combinatorica 12 (1992) 39-44 (extract only): n - C n^{11/20} < G(n) < n + 4 n^{2/3} for all n, and G(n) > n + c log n loglog n for infinitely many n. The claim is compatible. The p+3 limit concerns only 0/1 lifts of quadratics, not G.
- The upper bound G(m) <= m + 3.78 m^{2/3} + 4.76 m^{1/3} + 2 (extract, attributed to Osorio-Ruiz-Trujillo-Urbano, 2014, in Spanish) is also compatible.

## Overlap with earlier work
- m <= 100 is not new: one search summary says a Spanish-language paper reports G(m) >= m for all m <= 100 (attribution uncertain). Tables for m <= 100 are in Moreno-Games-Taylor 1993, Moreno-Golomb-Corrada 1997 ("Extended sonar sequences") and the 2022 IEEE Access paper. The write-up omits the 1997 paper; "extended" there means that blank columns are allowed, which is not the same as the p+2 and p+3 lifts.
- The 1992 result G(n) > n + c log n loglog n infinitely often suggests a similar row-saving idea to the "window" sequences. This is my inference; I have not seen the proof.
- I found no statement of the p+2 and p+3 lifts, nor of a check up to 890. The full texts where they would most likely appear were not accessible, so this is not evidence of novelty. The write-up itself says it does not know.

## Citation error
The claim cites Delgado Ordonez-Martos Ojeda-Trujillo as IEEE Access 10 (2022) **1132-1137**. The dblp record, as shown in a search extract, gives **3343-3350** (DOI 10.1109/ACCESS.2021.3139564, "New Constructions of Extended Sonar Sequences From Sidon Sets"). Correct this before any use. It affects no mathematical statement.

## Own computation
`scratch/verify/sonar_nov.py`: the p+2 and p+3 families satisfy the definition for all odd primes p < 400. All 890 sequences in `cert890.txt` have the right length and range, satisfy the definition, and cover exactly m = 1..890.

## Not opened
Full texts of the 1992, 1993, 1997, 2014 and 2022 papers, and Caicedo's 2016 thesis (Universidad del Valle). Not searched because blocked: Zenodo, Palomar, Semantic Scholar. MathWorld and dblp were seen as search extracts only.
