# Round two

Round two was stopped partway on December 25, 2026, and then sorted. It has its own count and is not part of the 177 of round one.

The run saved 115 answers. Up to three AI sessions worked on the same problem, so they cover 59 problems. Four more problems had an
accepted Lean proof but no answer file, which makes **63 problems**.

| Label | Problems |
|---|---|
| **Lean proof, no earlier solution found** | **12** |
| Lean proof of a better bound, problem still open | 1 |
| Lean proof, but solved earlier by others | 8 |
| Lean proof, partly solved earlier | 3 |
| Lean proof, follows from or very close to known results | 2 |
| Lean proof about the wording only | 2 |
| Written proof only, unchecked | 10 |
| Partial results, unchecked | 14 |
| Already solved by others, no new Lean proof | 9 |
| No progress | 2 |

**How far to trust this.** "Lean proof" means that the proof passed the Lean proof checker with standard axioms only. The proofs under the first two labels, and one of the two about wording (the torus), were also rechecked by this repository's public checker, and all 14 passed ([run 1](https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51857674735), [run 2](https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51858099963), [run 3](https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51858401332); run 1 shows eight failures because we gave those files a wrong mode name, and run 3 repeats them). The other Lean proofs were checked only during the run.
For the Lean results we searched arXiv, GitHub, Zenodo, Project Diderot and the web for earlier solutions, less deeply than in round one.
"No earlier solution found" does not prove that we were first. No mathematician has reviewed any of this. If you know an earlier
source, please open an issue.

The letters in the last column are the separate attempts at the same problem.

## Lean proof, no earlier solution found: 12

The statement in the Lean file was compared with the source for each of these.

| Source | Result | Files |
|---|---|---|
| [2307.03064](https://arxiv.org/abs/2307.03064) Question 8.4.2 | Yes: the theorem holds for every partition into rectangular blocks. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2307_03064_Question_8_4_2_and_the_five_block_open_problem_just_before_it_routeA) |
| [2411.18181](https://arxiv.org/abs/2411.18181) Section 5, Problems 1 and 3 | Both solved. Problem 1 also uses the main theorem of the source paper, which our Lean file does not reprove. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2411_18181_Section_5_open_problems_1_and_3_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2411_18181_Section_5_open_problems_1_and_3_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2411_18181_Section_5_open_problems_1_and_3_routeC) |
| [2502.12712](https://arxiv.org/abs/2502.12712) Conjecture 5.4 | False: a counterexample, an ideal in the monoid of triples of non-negative integers. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2502_12712_Conjecture_5_4_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2502_12712_Conjecture_5_4_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2502_12712_Conjecture_5_4_routeC) |
| [2506.20087](https://arxiv.org/abs/2506.20087) conjecture in the introduction | False: a counterexample graph with 11 vertices and 25 edges. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2506_20087_Introduction_paragraph_after_Conjecture_1_3_unnumbered_it_is__routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2506_20087_Introduction_paragraph_after_Conjecture_1_3_unnumbered_it_is__routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2506_20087_Introduction_paragraph_after_Conjecture_1_3_unnumbered_it_is__routeC) |
| [2508.18414](https://arxiv.org/abs/2508.18414) sharpness of the bound 1/3 | Not sharp: three random points in the plane form an obtuse triangle with probability at least 0.426, whatever the distribution (as long as they are almost surely not on one line). The source paper has 1/3, and known examples come close to 4/9. [Lean file](https://github.com/AccelerateHumanity/open-math-swarm/blob/cloud/r05/work/r05/accepted/own_arXiv_2508_18414_question_on_the_sharpn_78f5d82b.lean) | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2508_18414_Open_Problem_after_the_proof_of_Theorem_1_sharpness_of_the_bo_routeA) |
| [2605.09601](https://arxiv.org/abs/2605.09601) Conjecture 5.10 | True. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2605_09601_Conjecture_5_10_catalogue_2605_09601_03_routeA) |
| [2608.13738](https://arxiv.org/abs/2608.13738) Conjecture 1.1 | True: in the plane, the averages of pairs of points of A come within half of d(A) of every point of the convex hull of A, where d(A) is the largest distance from a point of the hull to A. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2608_13738_Conjecture_1_1_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2608_13738_Conjecture_1_1_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2608_13738_Conjecture_1_1_routeC) |
| [2609.25395](https://arxiv.org/abs/2609.25395) Conjecture 4.1 | False, already for the finite Coxeter group of type E₈ (two separate Lean proofs, [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_25395_Conjecture_4_1_catalogue_2609_25395_02_routeB) and [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_25395_Conjecture_4_1_catalogue_2609_25395_02_routeC)). Proof A uses an infinite group. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_25395_Conjecture_4_1_catalogue_2609_25395_02_routeA) |
| [2610.27229](https://arxiv.org/abs/2610.27229) Conjecture 1.2 (Linero Bas and Muñoz Guillermo) | False: a counterexample built from the tent map. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s02/work/s02/2610_27229_Conjecture_1_2_Linero_Bas_and_Munoz_Guillermo_Mathematics_9_2) |
| [2610.30975](https://arxiv.org/abs/2610.30975) Conjecture 1.1 (Burstein's Conjecture 11) | True: the two equivalences that were left, 2314 with 3124 and 2431 with 3241. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2610_30975_Conjecture_1_1_Burstein_Conjecture_11_the_two_remaining_equiv_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2610_30975_Conjecture_1_1_Burstein_Conjecture_11_the_two_remaining_equiv_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2610_30975_Conjecture_1_1_Burstein_Conjecture_11_the_two_remaining_equiv_routeC) |
| [2610.35502](https://arxiv.org/abs/2610.35502) Problem 5.6 | Yes. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2610_35502_Problem_5_6_catalogue_id_2610_35502_11_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2610_35502_Problem_5_6_catalogue_id_2610_35502_11_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2610_35502_Problem_5_6_catalogue_id_2610_35502_11_routeC) |
| [2611.40050](https://arxiv.org/abs/2611.40050) Lassak's zonotope conjecture, tetrahedron | True: the largest share is 4/9. We could not read Lassak's 1999 paper itself, only later papers that quote it. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s02/work/s02/2611_40050_Lassak_s_zonotope_conjecture_cited_on_p_3_of_2611_40050_from_) |

## A better bound: 1

Lean proof, and we found no earlier source for this bound.

| Source | Result | Files |
|---|---|---|
| [2611.21947](https://arxiv.org/abs/2611.21947) Problem 12, first part | In dimension 3 the bound 13/3 can be lowered to 21/5. The best value is still unknown. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_12_catalogue_2611_21947_12_routeA) |

## Solved earlier by others: 8

Our Lean proofs were found separately, but they are not the first solutions.

| Source | Earlier solution | Files |
|---|---|---|
| [2311.04889](https://arxiv.org/abs/2311.04889) Remark 6.9 | He, Zenodo 24699469, December 1, 2026 (since deleted from Zenodo; abstract at [DataCite](https://api.datacite.org/dois/10.5281/zenodo.24699469)) | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2311_04889_Remark_6_9_suspicion_Gamma_M_A_n_0_A_n_for_all_n_8_finiteness_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2311_04889_Remark_6_9_suspicion_Gamma_M_A_n_0_A_n_for_all_n_8_finiteness_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2311_04889_Remark_6_9_suspicion_Gamma_M_A_n_0_A_n_for_all_n_8_finiteness_routeC) |
| [2401.01238](https://arxiv.org/abs/2401.01238) Section 6, Conjecture 2 | Michał Frąg, [Zenodo 25116375](https://zenodo.org/records/25116375), December 12, 2026, with a more general theorem | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2401_01238_Section_6_Conjecture_2_also_arXiv_2410_10337_Section_6_item_3_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2401_01238_Section_6_Conjecture_2_also_arXiv_2410_10337_Section_6_item_3_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2401_01238_Section_6_Conjecture_2_also_arXiv_2410_10337_Section_6_item_3_routeC) |
| [2406.02971](https://arxiv.org/abs/2406.02971) Conjecture 5.2 | He, Zenodo 25192438, December 14, 2026 (since deleted from Zenodo; abstract at [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25192438)) | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2406_02971_Conjecture_5_2_routeA) |
| [2411.02667](https://arxiv.org/abs/2411.02667) Conjecture 13 | [iis:2612.00718](https://isitsolved.com/journal/daad3454e277), December 1, 2026, for every connected graph | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2411_02667_Conjecture_13_routeA) |
| [2503.09121](https://arxiv.org/abs/2503.09121) Conjecture 1.10 | [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/main/problems/ouyang-one-sided-restricted-sumsets/im-results/conjecture-1-10-counterexample-agent11.md), December 12, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2503_09121_Conjecture_1_10_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2503_09121_Conjecture_1_10_routeB) |
| [2610.19193](https://arxiv.org/abs/2610.19193) Conjecture 1 | [platers/mondrian-problem](https://github.com/platers/mondrian-problem/blob/main/papers/src/03-fixed-counts.tex), December 13, 2026 | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s04/work/s04/2610_19193_Conjecture_1) |
| [2611.21947](https://arxiv.org/abs/2611.21947) Problem 30 | [aadrianvv/kiwi-math-slopdrop](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/540d5820e06f6b2a1f684637407c94cf365247b9/results/discrete-geometry-and-tilings/s1185-makeev-rectangular-sandwich/PROOF.md), December 22, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_30_prob_rhombi_catalogue_2611_21947_30_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_30_prob_rhombi_catalogue_2611_21947_30_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_30_prob_rhombi_catalogue_2611_21947_30_routeC) |
| [2611.21947](https://arxiv.org/abs/2611.21947) Problem 50 | Talia, [Project Diderot](https://projectdiderot.com/papers/1bdf598f-764e-4b0d-b993-b8aa1b8b40b3), November 27, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_50_second_form_catalogue_2611_21947_50_routeA) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_50_second_form_catalogue_2611_21947_50_routeC) |

## Partly solved earlier: 3

Lean proof, but part of the answer was known.

| Source | What was known | Files |
|---|---|---|
| [2310.03230](https://arxiv.org/abs/2310.03230) Conjecture 24 | The author's later paper [arXiv:2509.21700](https://arxiv.org/abs/2509.21700) already replaces this rule and shows that one of its counts is ambiguous. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2310_03230_Conjecture_24_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2310_03230_Conjecture_24_routeB) |
| [2502.21294](https://arxiv.org/abs/2502.21294) Conjecture 1 | [BoundlessResearch/OpenProblems](https://github.com/BoundlessResearch/OpenProblems/pull/885), December 24, 2026, proves it in Lean for rational coefficients. Ours covers every field. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2502_21294_Conjecture_1_routeA) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2502_21294_Conjecture_1_routeC) |
| [2503.09484](https://arxiv.org/abs/2503.09484) Problems 4.6 and 4.8 | The first question of 4.6 was solved in [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) (November 2026). For 4.8, [slides by M. Woźniak](https://2pcc.tcs.uj.edu.pl/archive/2pcc-Mariusz-Wozniak.pdf) report spiders of this kind but give no example. Ours has 32 vertices. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2503_09484_Problem_4_8_with_Problem_4_6_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2503_09484_Problem_4_8_with_Problem_4_6_routeB) |

## Follows from or very close to known results: 2

Lean proof, but not new in substance.

| Source | Known result | Files |
|---|---|---|
| [2610.28213](https://arxiv.org/abs/2610.28213) open question on Max-ILP | Very close to Theorem 14 of Giannopoulos, Knauer and Rote, [arXiv:0906.3469](https://arxiv.org/abs/0906.3469). Ours is the version with bounded integers. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s04/work/s04/2610_28213_Open_question_tied_to_Theorem_8_Max_ILP_Concluding_Remarks) |
| [2611.21142](https://arxiv.org/abs/2611.21142) Remark 4.6 | Theorem 4.8 of Wang and Zhang, [arXiv:1703.04243](https://arxiv.org/abs/1703.04243) | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s07/work/s07/2611_21142_Remark_4_6_the_ellipse_inclusion_is_still_open_it_goes_back_t) |

## About the wording only: 2

The Lean proof settles the literal statement, not the question the authors had in mind.

| Source | Result | Files |
|---|---|---|
| [2508.16878](https://arxiv.org/abs/2508.16878) Problem 2.10 | False when read word for word. The intended question was answered by Bei and Wu, [arXiv:2611.03468](https://arxiv.org/abs/2611.03468). | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2508_16878_Problem_2_10_raised_by_Yufei_Zhao_stated_in_this_survey_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2508_16878_Problem_2_10_raised_by_Yufei_Zhao_stated_in_this_survey_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2508_16878_Problem_2_10_raised_by_Yufei_Zhao_stated_in_this_survey_routeC) |
| [2612.12601](https://arxiv.org/abs/2612.12601) Section 8, other graphs | The source asks for a statement for all sizes and does not claim one. We show that the 4 by 4 torus has no prime labeling, so a statement for all sizes needs that exception. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s08/work/s08/2612_12601_Section_8_Other_graphs) |

## Written proof only, unchecked: 10

An AI session wrote a proof, but Lean has not accepted it and nobody has checked it. Treat these as claims.

| Source | Claim | Files |
|---|---|---|
| [2301.01137](https://arxiv.org/abs/2301.01137) Conjecture 1.2 | Claims it is false, with a counterexample for k = 122. | [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2301_01137_Conjecture_1_2_routeC) |
| [2512.17451](https://arxiv.org/abs/2512.17451) Problem 1 | One route claims a full proof, the other a partial bound. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2512_17451_Problem_1_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r08/work/r08/2512_17451_Problem_1_routeB) |
| [2606.12129](https://arxiv.org/abs/2606.12129) Conjecture 8.6, with 8.4 for type B | Claims both are true. Three write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2606_12129_Conjecture_8_6_with_Conjecture_8_4_for_W_B_n_arXiv_v2_numberi_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2606_12129_Conjecture_8_6_with_Conjecture_8_4_for_W_B_n_arXiv_v2_numberi_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2606_12129_Conjecture_8_6_with_Conjecture_8_4_for_W_B_n_arXiv_v2_numberi_routeC) |
| [2607.03116](https://arxiv.org/abs/2607.03116) Conjecture 1.15 | Claims it is true, using published theorems on MV bases. Two write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2607_03116_Conjecture_1_15_equivariant_Schur_LPP_inequality_catalogue_26_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2607_03116_Conjecture_1_15_equivariant_Schur_LPP_inequality_catalogue_26_routeB) |
| [2609.30257](https://arxiv.org/abs/2609.30257) Conjecture 7.2.5 | Claims it is true. Three separate write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_30257_Conjecture_7_2_5_cj_homotopic2james_catalogue_2609_30257_02_s_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_30257_Conjecture_7_2_5_cj_homotopic2james_catalogue_2609_30257_02_s_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r03/work/r03/2609_30257_Conjecture_7_2_5_cj_homotopic2james_catalogue_2609_30257_02_s_routeC) |
| [2610.35502](https://arxiv.org/abs/2610.35502) Problem 5.5 | Claims yes, without a rate. Two write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2610_35502_Problem_5_5_catalogue_id_2610_35502_10_routeA) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2610_35502_Problem_5_5_catalogue_id_2610_35502_10_routeC) |
| [2611.09463](https://arxiv.org/abs/2611.09463) Questions 5 and 6 | Claims a full characterization. Three write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2611_09463_Questions_5_and_6_with_the_wording_of_Question_4_catalogue_id_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2611_09463_Questions_5_and_6_with_the_wording_of_Question_4_catalogue_id_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2611_09463_Questions_5_and_6_with_the_wording_of_Question_4_catalogue_id_routeC) |
| [2611.16017](https://arxiv.org/abs/2611.16017) Digne and Michel's Conjecture 2.2 | Claims it is true. Three write-ups. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s08/work/s08/2611_16017_Conjecture_1_0_3_3_1_7_Digne_Michel_Conjecture_2_2_of_Endomor_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s08/work/s08/2611_16017_Conjecture_1_0_3_3_1_7_Digne_Michel_Conjecture_2_2_of_Endomor_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s08/work/s08/2611_16017_Conjecture_1_0_3_3_1_7_Digne_Michel_Conjecture_2_2_of_Endomor_routeC) |
| [2611.21947](https://arxiv.org/abs/2611.21947) Problem 8(i) | Claims yes in every dimension from 3 on. Dimension 3 was claimed before by Sen Cao, [Zenodo 24968253](https://zenodo.org/records/24968253). | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_8_i_catalogue_2611_21947_08_tag_diam_nonsym_case_n_3__routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r01/work/r01/2611_21947_Problem_8_i_catalogue_2611_21947_08_tag_diam_nonsym_case_n_3__routeC) |
| [2612.09467](https://arxiv.org/abs/2612.09467) Question 4.1 | Claims yes for every period length. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s05/work/s05/2612_09467_Question_4_1) |

## Partial results, unchecked: 14

The problem is still open. The parts below are claimed in the write-ups and have not been checked.

| Source | Part claimed | Files |
|---|---|---|
| [2304.06620](https://arxiv.org/abs/2304.06620) Conjecture 5.8 | Every prime e and some prime powers. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2304_06620_Conjecture_5_8_with_Question_5_7_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2304_06620_Conjecture_5_8_with_Question_5_7_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r06/work/r06/2304_06620_Conjecture_5_8_with_Question_5_7_routeC) |
| [2307.03064](https://arxiv.org/abs/2307.03064) Conjecture C | A criterion and some cases. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r07/work/r07/2307_03064_Conjecture_C_also_Problem_1_9_a_of_arXiv_math_0211359_routeA) |
| [2308.12268](https://arxiv.org/abs/2308.12268) Conjecture 1.20 | Several families of cases. | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r02/work/r02/2308_12268_Conjecture_1_20_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r02/work/r02/2308_12268_Conjecture_1_20_routeC) |
| [2310.18163](https://arxiv.org/abs/2310.18163) Conjecture 3.2 | A criterion and weaker bounds. | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2310_18163_Conjecture_3_2_contributed_by_A_Calbet_routeB) |
| [2410.15118](https://arxiv.org/abs/2410.15118) Conjecture 3.3(b) | All complex matrices, and real matrices for p up to about 1.467. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2410_15118_Conjecture_3_3_b_equivalent_to_a_and_c_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2410_15118_Conjecture_3_3_b_equivalent_to_a_and_c_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r04/work/r04/2410_15118_Conjecture_3_3_b_equivalent_to_a_and_c_routeC) |
| [2411.10593](https://arxiv.org/abs/2411.10593) Conjecture 1.12 | A structure result, not the conjecture. | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r12/work/r12/2411_10593_Conjecture_1_12_Padberg_Cornuejols_and_Zuluaga_routeB) |
| [2604.11922](https://arxiv.org/abs/2604.11922) Conjecture 6.2 | Some symmetric cases. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r02/work/r02/2604_11922_Conjecture_6_2_p_Stam_strict_inequality_conj_strict_catalogue_routeA) |
| [2609.05058](https://arxiv.org/abs/2609.05058) Conjecture 1.3 | All cases outside a thin range. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r02/work/r02/2609_05058_Conjecture_1_3_catalogue_2609_05058_03_routeA) |
| [2610.14892](https://arxiv.org/abs/2610.14892) Watanabe's conjecture | A family of cases. | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s03/work/s03/2610_14892_Watanabe_s_conjecture_Conjecture_1_of_arXiv_1109_2445_quoted__routeB) |
| [2610.23633](https://arxiv.org/abs/2610.23633) Problem 6.16 | The case m = 2. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s02/work/s02/2610_23633_Problem_6_16) |
| [2611.15358](https://arxiv.org/abs/2611.15358) Conjecture 4.1 | The case d = 2. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s08/work/s08/2611_15358_Conjecture_4_1) |
| [2611.30684](https://arxiv.org/abs/2611.30684) Conjecture 5.11 | Rectangular shapes, and small cases by computer. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_30684_Conjecture_5_11) |
| [2611.37797](https://arxiv.org/abs/2611.37797) Question 1 | Components of at most 10 vertices, by computer. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s10/work/s10/2611_37797_Question_1_Section_4) |
| [2612.06746](https://arxiv.org/abs/2612.06746) minimum nonplanar weight | A stronger version of one step of the paper. | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s06/work/s06/2612_06746_Theorem_1_2_Conclusion_open_exact_minimum_nonplanar_weight) |

## Already solved by others: 9

The sessions found an existing solution and stopped, or it was found later.

| Source | Solution | Files |
|---|---|---|
| [2306.04115](https://arxiv.org/abs/2306.04115) Conjecture 7 | [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), problem mo-75585 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2306_04115_Conjecture_7_Roberts_special_case_of_Conjecture_9_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2306_04115_Conjecture_7_Roberts_special_case_of_Conjecture_9_routeB) |
| [2405.15300](https://arxiv.org/abs/2405.15300) Conjecture 2 | A. Rizzoli, preprint 2026, according to the Kourovka Notebook, Problem 21.3(a), [arXiv:1401.0300](https://arxiv.org/abs/1401.0300) | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2405_15300_Conjecture_2_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2405_15300_Conjecture_2_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2405_15300_Conjecture_2_routeC) |
| [2408.00262](https://arxiv.org/abs/2408.00262) Question VII.4, first part | Das, de Groot and Shillito, Proof Theory Blog, October 3, 2025 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2408_00262_Open_question_VII_4_first_part_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2408_00262_Open_question_VII_4_first_part_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r09/work/r09/2408_00262_Open_question_VII_4_first_part_routeC) |
| [2503.16403](https://arxiv.org/abs/2503.16403) Conjecture 7.10 | T. Correia, [Zenodo 25343714](https://doi.org/10.5281/zenodo.25343714), December 17, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2503_16403_Conjecture_7_10_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2503_16403_Conjecture_7_10_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2503_16403_Conjecture_7_10_routeC) |
| [2609.10148](https://arxiv.org/abs/2609.10148) Conjecture 4.5 | Zhang and Li, [arXiv:2609.23343](https://arxiv.org/abs/2609.23343) | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2609_10148_Conjecture_4_5_dichotomy_which_implies_Conjecture_4_1_catalog_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2609_10148_Conjecture_4_5_dichotomy_which_implies_Conjecture_4_1_catalog_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r10/work/r10/2609_10148_Conjecture_4_5_dichotomy_which_implies_Conjecture_4_1_catalog_routeC) |
| [2609.12983](https://arxiv.org/abs/2609.12983) Conjecture 5.3 | Zenodo 24956176 (since deleted from Zenodo; abstract at [DataCite](https://api.datacite.org/dois/10.5281/zenodo.24956176)). Our folder has its own written proof. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r05/work/r05/2609_12983_Conjecture_5_3_conj_homomesy_catalogue_2609_12983_01_extends__routeA) |
| [2610.24758](https://arxiv.org/abs/2610.24758) Conjecture 1 | [emzeay/degni-drisko-conjecture](https://github.com/emzeay/degni-drisko-conjecture), December 5, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s03/work/s03/2610_24758_Conjecture_1_Degni_Drisko_prime_case_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s03/work/s03/2610_24758_Conjecture_1_Degni_Drisko_prime_case_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s03/work/s03/2610_24758_Conjecture_1_Degni_Drisko_prime_case_routeC) |
| [2611.28340](https://arxiv.org/abs/2611.28340) Conjecture 2 | [3956418278-dotcom/allred-mudrock-lean4](https://github.com/3956418278-dotcom/allred-mudrock-lean4), November 27, 2026 | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_28340_Conjecture_2_Allred_and_Mudrock_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_28340_Conjecture_2_Allred_and_Mudrock_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_28340_Conjecture_2_Allred_and_Mudrock_routeC) |
| [2611.32276](https://arxiv.org/abs/2611.32276) Problem 1 | A. Wadhawan, [SoulSniper-V2/weak-oddness-sharpness](https://github.com/SoulSniper-V2/weak-oddness-sharpness), November 27, 2026 | [files](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_32276_Problem_1) |

## No progress: 2

Listed so that nobody repeats the same attempts.

| Source | What is there | Files |
|---|---|---|
| [2604.19094](https://arxiv.org/abs/2604.19094) Conjecture 1.6 (planar Linek's problem) | Searches only. | [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/r11/work/r11/2604_19094_Conjecture_1_6_Planar_Linek_s_Problem_catalogue_2604_19094_03_routeB) |
| [2611.11865](https://arxiv.org/abs/2611.11865) Conjecture 1.4 (Havas) | Reductions only. | [A](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_11865_Conjecture_1_4_Havas_conjecture_routeA) [B](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_11865_Conjecture_1_4_Havas_conjecture_routeB) [C](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/s09/work/s09/2611_11865_Conjecture_1_4_Havas_conjecture_routeC) |

Folders on the branches `cloud/r01` to `cloud/r12`, `cloud/s01` to `cloud/s10` and `cloud/t01` that are not listed here hold unfinished
notes without a result.
