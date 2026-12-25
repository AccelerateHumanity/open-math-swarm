export const meta = {
  name: 'math-swarm-q03',
  description: 'Open-problem queue, slice q03 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/RegularPrimes.lean",
  "about": "Open statements: regularprime_conjecture.",
  "second": true
 },
 {
  "file": "Paper/Smale06.lean",
  "about": "Open statements: smale_6."
 },
 {
  "file": "Wikipedia/ReconstructionConjecture.lean",
  "about": "Open statements: reconstruction_conjecture, edge_reconstruction_conjecture.",
  "second": true
 },
 {
  "file": "Paper/SimonsGlobalExistence.lean",
  "about": "Open statements: almost_everywhere_global."
 },
 {
  "file": "Wikipedia/RationalDistanceProblem.lean",
  "about": "Open statements: rational_distance_problem.",
  "second": true
 },
 {
  "file": "Paper/SerreUniformity.lean",
  "about": "Open statements: serre_uniformity, serre_uniformity.variants.bound_37."
 },
 {
  "file": "Wikipedia/QuasiperfectNumbers.lean",
  "about": "Open statements: exists_quasiperfect.",
  "second": true
 },
 {
  "file": "Paper/SelfDualCode72.lean",
  "about": "Open statements: self_dual_code_72."
 },
 {
  "file": "Wikipedia/QuartanPrime.lean",
  "about": "Open statements: infinite_quartan_primes.",
  "second": true
 },
 {
  "file": "Paper/PiatetskiShapiroConjecture.lean",
  "about": "Open statements: piatetski_shapiro_conjecture, piatetski_shapiro_conjecture.variants.infinitely_many."
 },
 {
  "file": "Wikipedia/ProthPrime.lean",
  "about": "Open statements: infinitely_many_proth_primes, infinitely_many_proth_primes_multiplier_three.",
  "second": true
 },
 {
  "file": "Paper/PfisterPythagorasNumber.lean",
  "about": "Open statements: pfister_problem, pfister_problem.variants.eq_two_pow."
 },
 {
  "file": "Wikipedia/PropertyB.lean",
  "about": "Open statements: erdos_lovasz_conjecture.",
  "second": true
 },
 {
  "file": "Paper/PartitionParity.lean",
  "about": "Open statements: parkin_shanks, ono.polynomial."
 },
 {
  "file": "Wikipedia/PrimorialPrime.lean",
  "about": "Open statements: infinitely_many_primorial_primes, infinitely_many_primorial_primes.variants.kummer, infinitely_many_primorial_primes.variants.composite, infinitely_many_primorial_primes.variants.composite_euclid, infinitely_many_primorial_primes.variants.composite_kummer.",
  "second": true
 },
 {
  "file": "Paper/OnceReinforcedRandomWalkZ2Conjecture.lean",
  "about": "Open statements: sidoravicius_orrw_z2_recurrence_conjecture."
 },
 {
  "file": "Wikipedia/PrimesAndPerfectSquares.lean",
  "about": "Open statements: infinite_prime_sq_add_one.",
  "second": true
 },
 {
  "file": "Paper/NavarroTiepCharacterFieldsConjecture.lean",
  "about": "Open statements: navarro_tiep_character_fields_conjecture."
 },
 {
  "file": "Wikipedia/PrimeTriplets.lean",
  "about": "Open statements: prime_triplets.",
  "second": true
 },
 {
  "file": "Paper/ModularIsomorphismProblemOddPrime.lean",
  "about": "Open statements: modular_isomorphism_problem_odd_prime."
 },
 {
  "file": "Wikipedia/PostCorrespondenceProblem.lean",
  "about": "Open statements: pcp_three_decidable, pcp_four_decidable.",
  "second": true
 },
 {
  "file": "Paper/MixedLogitVanishingDerivatives.lean",
  "about": "Open statements: unique_vanishing_order."
 },
 {
  "file": "Wikipedia/PollocksConjecture.lean",
  "about": "Open statements: pollock_tetrahedral, pollock_tetrahedral.salzer_levine.",
  "second": true
 },
 {
  "file": "Paper/ManickamMiklosSinghiConjecture.lean",
  "about": "Open statements: manickam_miklos_singhi_conjecture."
 },
 {
  "file": "Wikipedia/PiltzDivisorProblem.lean",
  "about": "Open statements: piltz_divisor_problem.",
  "second": true
 },
 {
  "file": "Paper/MakowskiSchinzelConjecture.lean",
  "about": "Open statements: makowski_schinzel_conjecture."
 },
 {
  "file": "Wikipedia/PierpontPrime.lean",
  "about": "Open statements: infinitely_many_pierpont_primes.",
  "second": true
 },
 {
  "file": "Paper/FoxSliceRibbonConjecture.lean",
  "about": "Open statements: fox_slice_ribbon_conjecture."
 },
 {
  "file": "Wikipedia/PerfectNumbers.lean",
  "about": "Open statements: infinitely_many_perfect, infinitely_many_even_perfect, odd_perfect_number_conjecture.",
  "second": true
 },
 {
  "file": "Paper/FourierRestrictionConjecture.lean",
  "about": "Open statements: fourier_restriction_conjecture, fourier_restriction_conjecture.variants.dim_three_linfty."
 },
 {
  "file": "Wikipedia/Oppermann.lean",
  "about": "Open statements: oppermann_conjecture.parts.i, oppermann_conjecture.parts.ii, oppermann_conjecture, oppermann_conjecture.large_x.",
  "second": true
 },
 {
  "file": "Paper/FiniteLocallyFreeGroupSchemeExponent.lean",
  "about": "Open statements: optimal_exponent."
 },
 {
  "file": "Wikipedia/MontgomeryPairCorrelationConjecture.lean",
  "about": "Open statements: montgomery_pair_correlation_conjecture, montgomery_pair_correlation_conjecture.variants.general_interval.",
  "second": true
 },
 {
  "file": "Paper/EnergyIndependence.lean",
  "about": "Open statements: uniform_gap."
 },
 {
  "file": "Wikipedia/MinimalPrime.lean",
  "about": "Open statements: base_seventeen_f19_family_minimal_prime_question.",
  "second": true
 },
 {
  "file": "Paper/EisenbudGreenHarris.lean",
  "about": "Open statements: eisenbud_green_harris."
 },
 {
  "file": "Wikipedia/MillerRabinWitness.lean",
  "about": "Open statements: maxLeastWitness_order, maxLeastWitness_order.variants.lower, maxLeastWitness_order.variants.upper.",
  "second": true
 },
 {
  "file": "Paper/Dubner.lean",
  "about": "Open statements: dubner_conjecture."
 },
 {
  "file": "Wikipedia/MarkovNumbers.lean",
  "about": "Open statements: markov_unicity_conjecture.",
  "second": true
 },
 {
  "file": "Paper/DisjointNPPairs.lean",
  "about": "Open statements: no_complete_disjoint_NP_pair, no_complete_disjoint_coNP_pair."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q03', files })
