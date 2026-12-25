export const meta = {
  name: 'math-swarm-q01',
  description: 'Open-problem queue, slice q01 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Arxiv/2402.04572/ThomassenChord.lean",
  "open": [
   "thomassen_chord_conjecture",
   "harvey_conjecture",
   "zhan_conjecture"
  ]
 },
 {
  "file": "Arxiv/2403.17783/QuasiprimitiveIntersecting.lean",
  "open": [
   "quasiprimitive_intersecting_bound"
  ],
  "claims": [
   "issue 10036 (closed, 2026-12-10, Arav-Bhandari): Add conjecture from arXiv 2403.17783 (Li, Pantangi, Song, Xie, intersecting subsets in quasiprimitive groups) https://github.com/google-deepmind/formal-conjectures/issues/10036"
  ]
 },
 {
  "file": "Arxiv/2404.02329/LeastPrimeInAP.lean",
  "open": [
   "least_prime_upper",
   "least_prime_lower",
   "wagstaffRatio_limsup",
   "wagstaffRatio_liminf"
  ]
 },
 {
  "file": "Arxiv/2408.12441/MinimalRamificationAutomorphismGroups.lean",
  "open": [
   "exists_extension_ramified_at_most_one_place"
  ],
  "claims": [
   "issue 10017 (closed, 2026-12-09, Arav-Bhandari): Add Entin minimal ramification conjecture for automorphism groups (arXiv 2408.12441) https://github.com/google-deepmind/formal-conjectures/issues/10017"
  ]
 },
 {
  "file": "Arxiv/2408.13346/PartitionsElementarySymmetric.lean",
  "open": [
   "oddCount_three_ge_distinctCount_three"
  ],
  "claims": [
   "pull request 11798 (open, 2026-12-24, n1ghtr1der365): feat(Arxiv/2408.13346/PartitionsElementarySymmetric): add solved n >= 100000 variant with Palomar proof [oddCount_three_ge_distinctCount_three] https://github.com/google-deepmind/formal-conjectures/pull/11798"
  ]
 },
 {
  "file": "Arxiv/2501.13670/TanglegramReconstruction.lean",
  "open": [
   "reconstruction"
  ],
  "claims": [
   "pull request 11459 (open, 2026-12-23, bocowgill): feat: add the tanglegram reconstruction question [reconstruction] https://github.com/google-deepmind/formal-conjectures/pull/11459"
  ]
 },
 {
  "file": "Arxiv/2602.19669/GrunbaumConjecture.lean",
  "open": [
   "grunbaum_cycles",
   "grunbaum_paths"
  ],
  "claims": [
   "issue 9895 (closed, 2026-12-09, Arav-Bhandari): Grunbaum conjecture on longest cycles and paths (arXiv 2602.19669) https://github.com/google-deepmind/formal-conjectures/issues/9895"
  ]
 },
 {
  "file": "Arxiv/2607.06396/AlonTarsi.lean",
  "open": [
   "alon_tarsi_short_cycle_cover"
  ]
 },
 {
  "file": "Arxiv/2610.32192/HexagonalIdentifyingCodes.lean",
  "open": [
   "hex_grid_identifying_code_density"
  ],
  "claims": [
   "issue 9840 (closed, 2026-12-09, Arav-Bhandari): Add minimum identifying code density of the hexagonal grid (arXiv 2610.32192) https://github.com/google-deepmind/formal-conjectures/issues/9840"
  ]
 },
 {
  "file": "Arxiv/2611.00868/AlphaStability.lean",
  "open": [
   "half_stability_conjecture"
  ],
  "claims": [
   "issue 9935 (closed, 2026-12-09, Arav-Bhandari): Formalize the alpha-stability conjectures for Boolean functions (arXiv 2611.00868) https://github.com/google-deepmind/formal-conjectures/issues/9935"
  ]
 },
 {
  "file": "Arxiv/2611.07082/DenseHalfK4Free.lean",
  "open": [
   "k4_free_balanced_bipartition"
  ],
  "claims": [
   "issue 9814 (closed, 2026-12-09, Arav-Bhandari): Formalise the dense half conjecture for K4-free graphs (arXiv:2611.07082) https://github.com/google-deepmind/formal-conjectures/issues/9814",
   "pull request 10961 (open, 2026-12-20, shaivsaga): feat(Arxiv/2611.07082): add solved bound below 0.0671 https://github.com/google-deepmind/formal-conjectures/pull/10961"
  ]
 },
 {
  "file": "Arxiv/2611.21726/HolographicSuperbalance.lean",
  "open": [
   "exists_non_superbalanced_facet_witness"
  ],
  "claims": [
   "pull request 11467 (merged, 2026-12-23, bocowgill): feat(Arxiv): add the six-party holographic superbalance question https://github.com/google-deepmind/formal-conjectures/pull/11467"
  ]
 },
 {
  "file": "Arxiv/2612.03291/RecamanAtHighAltitude.lean",
  "open": [
   "recaman_little_o",
   "recaman_subtraction_frequency"
  ],
  "claims": [
   "issue 9797 (closed, 2026-12-09, Arav-Bhandari): Formalise the growth of Recamán's sequence (arXiv:2612.03291) https://github.com/google-deepmind/formal-conjectures/issues/9797"
  ]
 },
 {
  "file": "Arxiv/2612.03591/OlsonConstants.lean",
  "open": [
   "erdos_olson_threshold",
   "subocz_conjecture"
  ],
  "claims": [
   "issue 9801 (closed, 2026-12-09, Arav-Bhandari): Formalise the Erdős threshold and Subocz conjecture on Olson constants (arXiv:2612.03591) https://github.com/google-deepmind/formal-conjectures/issues/9801",
   "pull request 11462 (merged, 2026-12-23, Heman10x-NGU): test(Arxiv/2612.03591): add API bounds and small-group Olson constants [erdos_olson_threshold, subocz_conjecture] https://github.com/google-deepmind/formal-conjectures/pull/11462"
  ]
 },
 {
  "file": "Arxiv/2612.11566/LineAllEvenSets.lean",
  "open": [
   "no_all_even_set_in_R3",
   "smallest_non_planar_line_all_even"
  ],
  "claims": [
   "issue 9799 (closed, 2026-12-09, Arav-Bhandari): Formalise all-even and line-all-even sets (arXiv:2612.11566) https://github.com/google-deepmind/formal-conjectures/issues/9799"
  ]
 },
 {
  "file": "Arxiv/math.0406252/TriangularPacking.lean",
  "open": [
   "triangular_packing"
  ]
 },
 {
  "file": "Paper/BergmanToeplitzZeroProductProblem.lean",
  "open": [
   "bergman_toeplitz_zero_product_problem"
  ],
  "claims": [
   "pull request 11412 (merged, 2026-12-23, AIandLabor): feat: formalize zero-product problem for Toeplitz operators on the Bergman space [bergman_toeplitz_zero_product_problem] https://github.com/google-deepmind/formal-conjectures/pull/11412"
  ]
 },
 {
  "file": "Paper/CardinalityLindelof.lean",
  "open": [
   "HasGδSingletons.lindelof_card"
  ],
  "claims": [
   "issue 5698 (closed, 2026-09-11, tadamcz): Paper/CardinalityLindelof: `HasGδSingletons.lindelof_card` quantifies over all topological spaces, not Tychonoff ones [HasGδSingletons.lindelof_card] https://github.com/google-deepmind/formal-conjectures/issues/5698"
  ]
 },
 {
  "file": "Paper/CatchUpConjecture.lean",
  "open": [
   "value_of_even_mul_succ_self_div_two"
  ],
  "claims": [
   "issue 4834 (open, 2026-08-07, bocowgill): Proposal: normalized post-opening API for Catch-Up https://github.com/google-deepmind/formal-conjectures/issues/4834"
  ]
 },
 {
  "file": "Paper/ChowlaNonvanishingConjecture.lean",
  "open": [
   "chowla_nonvanishing_conjecture"
  ]
 },
 {
  "file": "Paper/DeGiorgi.lean",
  "open": [
   "DeGiorgi_six",
   "DeGiorgi_seven"
  ],
  "claims": [
   "pull request 9379 (open, 2026-12-06, VictorLiwentao): fix(Paper/DeGiorgi): mark De Giorgi's conjecture solved in dimensions 4 to 8 [DeGiorgi_le_eight, DeGiorgi_four, DeGiorgi_five, DeGiorgi_eight] https://github.com/google-deepmind/formal-conjectures/pull/9379",
   "pull request 4322 (closed, 2026-06-25, jvanwinden): feat(Papers/DeGiorgi): De Giorgi's conjecture https://github.com/google-deepmind/formal-conjectures/pull/4322",
   "issue 6915 (open, 2026-10-07, mo271): Paper/DeGiorgi: De Giorgi's conjecture holds in dimension at most 8 [DeGiorgi_le_eight, DeGiorgi_four, DeGiorgi_seven, DeGiorgi_eight] https://github.com/google-deepmind/formal-conjectures/issues/6915"
  ]
 },
 {
  "file": "Paper/EnergyIndependence.lean",
  "open": [
   "uniform_gap"
  ]
 },
 {
  "file": "Paper/MakowskiSchinzelConjecture.lean",
  "open": [
   "makowski_schinzel_conjecture"
  ]
 },
 {
  "file": "Paper/MixedLogitVanishingDerivatives.lean",
  "open": [
   "unique_vanishing_order"
  ]
 },
 {
  "file": "Paper/OnceReinforcedRandomWalkZ2Conjecture.lean",
  "open": [
   "sidoravicius_orrw_z2_recurrence_conjecture"
  ],
  "claims": [
   "pull request 11432 (merged, 2026-12-23, AIandLabor): Formalize Sidoravicius's Once-Reinforced Random Walk Recurrence Conjecture on ℤ² [sidoravicius_orrw_z2_recurrence_conjecture] https://github.com/google-deepmind/formal-conjectures/pull/11432"
  ]
 },
 {
  "file": "Paper/PiatetskiShapiroConjecture.lean",
  "open": [
   "piatetski_shapiro_conjecture",
   "piatetski_shapiro_conjecture.variants.infinitely_many"
  ]
 },
 {
  "file": "Paper/SelfDualCode72.lean",
  "open": [
   "self_dual_code_72"
  ]
 },
 {
  "file": "Paper/Smale06.lean",
  "open": [
   "smale_6"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter13.lean",
  "open": [
   "problem_336",
   "problem_336_hereditary",
   "problem_337",
   "problem_338",
   "problem_339",
   "problem_339_tychonoff",
   "problem_340",
   "problem_341",
   "problem_341_tychonoff",
   "problem_343",
   "problem_344",
   "problem_344_hausdorff",
   "problem_344_regular",
   "problem_344_tychonoff"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter19.lean",
  "open": [
   "problem_405",
   "problem_406",
   "problem_407",
   "problem_408",
   "problem_407_c_set",
   "problem_409",
   "problem_407_veksler",
   "problem_410_bounding",
   "problem_412",
   "problem_413"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter20.lean",
  "open": [
   "problem_415",
   "problem_416",
   "problem_417",
   "problem_418",
   "problem_419",
   "problem_420",
   "problem_421",
   "problem_421_succ",
   "problem_422",
   "problem_423"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter25.lean",
  "open": [
   "problem_454",
   "problem_461",
   "problem_463"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter26.lean",
  "open": [
   "problem_464",
   "problem_465",
   "problem_466",
   "problem_467",
   "problem_468",
   "problem_469",
   "problem_470",
   "problem_471",
   "problem_472",
   "problem_473",
   "problem_474",
   "problem_475",
   "problem_476",
   "problem_477",
   "problem_478",
   "problem_479",
   "problem_480",
   "problem_481",
   "problem_482",
   "problem_483",
   "problem_484",
   "problem_485"
  ]
 },
 {
  "file": "Books/OpenProblemsInTopologyII/Chapter27.lean",
  "open": [
   "problem_487",
   "problem_488",
   "problem_489",
   "problem_490",
   "problem_491",
   "problem_492",
   "problem_493",
   "problem_498",
   "problem_499",
   "problem_500",
   "problem_501",
   "problem_502",
   "problem_505"
  ]
 },
 {
  "file": "Other/LovaszPathRemoval.lean",
  "open": [
   "lovasz_path_removal",
   "lovasz_path_removal.variants.not_induced"
  ]
 },
 {
  "file": "Other/PentagonProblem.lean",
  "open": [
   "pentagon_problem",
   "pentagon_problem.variants.petersen"
  ],
  "claims": [
   "pull request 11780 (open, 2026-12-24, ymontenegro): feat(Other/WeakPentagonProblem): add the weak pentagon problem https://github.com/google-deepmind/formal-conjectures/pull/11780"
  ]
 },
 {
  "file": "Other/ThreePrimitiveRoot.lean",
  "open": [
   "three_primitive_root",
   "three_primitive_root.variants.not_qth_power_residue"
  ],
  "second": true
 },
 {
  "file": "Mathoverflow/132687.lean",
  "open": [
   "mathoverflow_132687"
  ]
 },
 {
  "file": "OpenQuantumProblems/34.lean",
  "open": [
   "oqp_34.variants.three_settings_two_outcomes",
   "oqp_34.variants.two_settings_three_outcomes"
  ]
 },
 {
  "file": "OpenQuantumProblems/40.lean",
  "open": [
   "refined_bmv.parts.lower"
  ]
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q01', files })
