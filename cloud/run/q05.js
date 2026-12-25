export const meta = {
  name: 'math-swarm-q05',
  description: 'Open-problem queue, slice q05 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/Hadamard.lean",
  "about": "Open statements: HadamardConjecture.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/15.lean",
  "about": "Open statements: separability_from_spectrum."
 },
 {
  "file": "Wikipedia/Grimm.lean",
  "about": "Open statements: grimm_conjecture, grimm_conjecture_weak.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/14.lean",
  "about": "Open statements: tough_error_models."
 },
 {
  "file": "Wikipedia/GraphIsomorphism.lean",
  "about": "Open statements: isPolyTime_graphIsomorphic.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/13.lean",
  "about": "Open statements: mutuallyUnbiasedBases_dim6, mutuallyUnbiasedBases_dim10, mutuallyUnbiasedBases_dim12, mutuallyUnbiasedBases_dim14, mutuallyUnbiasedBases_dim15, mutuallyUnbiasedBases."
 },
 {
  "file": "Wikipedia/Goormaghtigh.lean",
  "about": "Open statements: goormaghtigh_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/87207.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/Fuglede.lean",
  "about": "Open statements: FugledeConjecture.variants.dim_1.",
  "second": true
 },
 {
  "file": "OEIS/83753.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/FrobergConjecture.lean",
  "about": "Open statements: froberg_conjecture, froberg_conjecture.variants.infinite_field.",
  "second": true
 },
 {
  "file": "OEIS/71524.lean",
  "about": "Open statements: conjecture1, conjecture2."
 },
 {
  "file": "Wikipedia/FortuneConjecture.lean",
  "about": "Open statements: fortune_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/5385.lean",
  "about": "Open statements: safe_prime_between."
 },
 {
  "file": "Wikipedia/Firoozbakht.lean",
  "about": "Open statements: firoozbakht_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/53067.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/FiniteLatticeRepresentationProblem.lean",
  "about": "Open statements: finite_lattice_representation_problem, finite_lattice_representation_problem.variants.upper_interval.",
  "second": true
 },
 {
  "file": "OEIS/53000.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/EswarathasanLevineConjecture.lean",
  "about": "Open statements: eswarathasan_levine_harmonic_conjecture, eswarathasan_levine_harmonic_primes_infinite.",
  "second": true
 },
 {
  "file": "OEIS/5153.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/ErdosUlamProblem.lean",
  "about": "Open statements: erdos_ulam_problem.",
  "second": true
 },
 {
  "file": "OEIS/5132.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/ErdosMoser.lean",
  "about": "Open statements: erdos_moser_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/46969.lean",
  "about": "Open statements: conjecture1."
 },
 {
  "file": "Wikipedia/Emirp.lean",
  "about": "Open statements: infinitude_question.",
  "second": true
 },
 {
  "file": "OEIS/354971.lean",
  "about": "Open statements: longest_run."
 },
 {
  "file": "Wikipedia/EllipticDivisibilitySequence.lean",
  "about": "Open statements: einsiedler_everest_ward_finite_primes.",
  "second": true
 },
 {
  "file": "OEIS/3022.lean",
  "about": "Open statements: a_29."
 },
 {
  "file": "Wikipedia/EllipticCurveRank.lean",
  "about": "Open statements: half_rank_zero_and_half_rank_one, goldfeld_conjecture, goldfeld_conjecture.variants.squarefree, unbounded_rank_conjecture, finite_twentyone_lt_finrank, rank_height_count_asymptotic, twentyone_le_rank_height_count_asymptotic, rank_claudeAlpogeHowell31, rank_ranksunbounded30, rank_elkiesKlagsbrun29, rank_elkies28.",
  "second": true
 },
 {
  "file": "OEIS/282355.lean",
  "about": "Open statements: superprime_semiprime_representations."
 },
 {
  "file": "Wikipedia/ElliottHalberstamConjecture.lean",
  "about": "Open statements: elliott_halberstam.",
  "second": true
 },
 {
  "file": "OEIS/282192.lean",
  "about": "Open statements: prime_squarefree_semiprime_sums."
 },
 {
  "file": "Wikipedia/DiscreteLogarithm.lean",
  "about": "Open statements: isPolyTime_discreteLogDecision.",
  "second": true
 },
 {
  "file": "OEIS/262781.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3."
 },
 {
  "file": "Wikipedia/DirichletDivisorProblem.lean",
  "about": "Open statements: dirichlet_divisor_problem.",
  "second": true
 },
 {
  "file": "OEIS/262446.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Wikipedia/DiophantineTuple.lean",
  "about": "Open statements: hasUniqueExtension_of_forall, rational_7_tuple.",
  "second": true
 },
 {
  "file": "OEIS/262403.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4."
 },
 {
  "file": "Wikipedia/DescartesNumber.lean",
  "about": "Open statements: descartes_number_unique.",
  "second": true
 },
 {
  "file": "OEIS/261876.lean",
  "about": "Open statements: conjecture_1, conjecture_3."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q05', files })
