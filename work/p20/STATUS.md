# Session p20: status when the run was stopped early

All 7 batches were scouted; 23 conjectures were chosen, 22 have a `result.json`. The checker accepted Lean files for 21 of them, and
both reviews (meaning, proof) said ok for all 21. The priority searches of the final review are still to be done.

**No earlier solution found so far (12).** Zenodo, Palomar and citation indexes could not be opened, so this is not proof of novelty:
2303.03291 Conj 2.2; 2305.05304 Conj 9.2 (false); 2305.14027 Groetzsch graph question (no); 2307.05536 Remark 3.8 (yes) and
Remark 3.11 (yes, an easy consequence of von Neumann's theorem); 2310.13777 Conj 1.5; 2401.11152 Questions 6.9 (no) and 6.11 (yes);
2403.06291 Conj 13; 2404.13251 Question 8.2 (no); 2409.20106 Problem G; 2411.06325 Conj 22, case R_4 (false).

**Settled earlier by others (9).** The review files of some of these still say "resolves_open_problem"; this list replaces that label.

| Statement | Earlier solution |
|---|---|
| 2302.04022 Conj 4.1, 6.1 | T. B. Hughes, PALOMAR-2026-11-28-000083, github.com/mathdiscoveries/cayley-graphs-second-eigenvalue |
| 2307.05536 Conj 4.10, 4.13 | E. Hou and Principia Math, 31 Aug 2026, github.com/antoshashakov/Principia-Math-Solutions, mathdb/359102 |
| 2309.05340 Question 10.6, Conj 10.7 | Zenodo 24859684 and 24859603, Dec 2026 (extracts only; for 10.7 very probable, not confirmed) |
| 1910.04258 Conj 1.3 | D. Bhattacharjee, Zenodo 24169702, 12 Nov 2026 (extracts only) |
| 2404.01783 Conj 21 | corrected range n >= 6: H. Tang, L. L. Liu, arXiv:2611.00912, Lemma 3.6, with Mantaci's theorem; false at n = 5 |
| 2311.10087 Question 3.2 | github.com/xiao-qiu-qiu/bernoulli-concentration-lean v1.0.0, 16 Dec 2026 |

**Misprint (1).** 2309.14664 Conj 5.1 is false as printed for a trivial reason; not a result about the intended conjecture.

**Not completed (2).** 2305.14027 Question 9: stopped, no verdict. 2311.10087 Question 3.2: the written proof passed the referee, the Lean
proof is unfinished (`draft_partial.lean`, last compile had errors).
