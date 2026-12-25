export const meta = {
  name: 'math-swarm-q01',
  description: 'Open-problem queue, slice q01 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/ZarembaConjecture.lean",
  "about": "Open statements: zaremba_conjecture, zaremba_conjecture.variants.exact, hensley_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/conjecture_1_3_to_2_3.lean",
  "about": "Open statements: conjecture_1_3_to_2_3."
 },
 {
  "file": "Wikipedia/WoodalPrimes.lean",
  "about": "Open statements: infinitely_many_woodall_primes.",
  "second": true
 },
 {
  "file": "Wikipedia/WordRepresentableGraph.lean",
  "about": "Open statements: representation_number_gt_half."
 },
 {
  "file": "Wikipedia/WolstenholmePrime.lean",
  "about": "Open statements: wolstenholme_prime_infinite.",
  "second": true
 },
 {
  "file": "Wikipedia/WeighingMatrix.lean",
  "about": "Open statements: weighing_matrix_conjecture."
 },
 {
  "file": "Wikipedia/WilsonPrime.lean",
  "about": "Open statements: infinitely_many_wilson_primes.",
  "second": true
 },
 {
  "file": "Wikipedia/VizingConjecture.lean",
  "about": "Open statements: vizing_conjecture."
 },
 {
  "file": "Wikipedia/WilfNumericalSemigroupConjecture.lean",
  "about": "Open statements: wilf_numerical_semigroup_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/TwinPrimes.lean",
  "about": "Open statements: twin_primes."
 },
 {
  "file": "Wikipedia/WieferichPseudoprime.lean",
  "about": "Open statements: exists_composite_wieferich_pseudoprime.",
  "second": true
 },
 {
  "file": "Wikipedia/TuzaConjecture.lean",
  "about": "Open statements: tuza_conjecture."
 },
 {
  "file": "Wikipedia/WieferichPrime.lean",
  "about": "Open statements: infinite_isWieferichPrime, isWieferichPrime_iff, infinite_isWieferichPrimeBase, exists_isWieferichPrimeBase_47.",
  "second": true
 },
 {
  "file": "Wikipedia/Transcendental.lean",
  "about": "Open statements: exp_add_pi_transcendental, exp_mul_pi_transcendental, exp_pow_pi_sq_transcendental, exp_exp_transcendental, pi_pow_exp_transcendental, pi_pow_sqrt_two_transcendental, pi_pow_pi_transcendental, pi_pow_pi_pow_pi_transcendental, pi_pow_pi_pow_pi_pow_pi_transcendental, pi_pow_pi_pow_pi_pow_pi_not_integer, rlog_pi_transcendental, rlog_rlog_two_transcendental."
 },
 {
  "file": "Wikipedia/WieferichMirimanoffPrime.lean",
  "about": "Open statements: exists_isWieferichPrime_and_isMirimanoffPrime, isMirimanoffPrime_iff.",
  "second": true
 },
 {
  "file": "Wikipedia/SquareRootSum.lean",
  "about": "Open statements: isPolyTime_squareRootSum, isPolyTime_squareRootSumTwoSided."
 },
 {
  "file": "Wikipedia/WallSunSun.lean",
  "about": "Open statements: exists_isWallSunSunPrime, infinite_isWallSunSunPrime, infinite_isWallSunSunPrime_of_disc_eq.",
  "second": true
 },
 {
  "file": "Wikipedia/SquarePacking.lean",
  "about": "Open statements: least_eleven_square_packing_in_square, least_seventeen_square_packing_in_square, least_twenty_one_circle_packing_in_square, least_fifteen_circle_packing_in_circle."
 },
 {
  "file": "Wikipedia/WagstaffPrime.lean",
  "about": "Open statements: infinitely_many_wagstaff_primes.",
  "second": true
 },
 {
  "file": "Wikipedia/SidorenkoConjecture.lean",
  "about": "Open statements: tournament_anti_sidorenko_trees_conjecture, tournament_anti_sidorenko_trees_conjecture_tournamenton."
 },
 {
  "file": "Wikipedia/UntouchableNumber.lean",
  "about": "Open statements: unique_odd_untouchable_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/NonInnerAutomorphism.lean",
  "about": "Open statements: berkovich_non_inner_automorphism_order_p."
 },
 {
  "file": "Wikipedia/TightClosure.lean",
  "about": "Open statements: isWeaklyFRegular_localization.",
  "second": true
 },
 {
  "file": "Wikipedia/NiemenmaaConjecture.lean",
  "about": "Open statements: niemenmaa_conjecture, abelian_inner_mapping_class_gt_three."
 },
 {
  "file": "Wikipedia/ThabitNumber.lean",
  "about": "Open statements: infinitely_many_thabit_primes, exists_thabit_amicable_exponent_gt_seven.",
  "second": true
 },
 {
  "file": "Wikipedia/NakaiConjecture.lean",
  "about": "Open statements: nakai_conjecture."
 },
 {
  "file": "Wikipedia/Taxicab.lean",
  "about": "Open statements: taxicab_for_5_2_2, taxicab_for_5_2_n.",
  "second": true
 },
 {
  "file": "Wikipedia/MultivariableMahlerMeasure.lean",
  "about": "Open statements: boyd_mahler_measure_set_closed_conjecture, boyd_mahler_measure_strict_hierarchy_conjecture."
 },
 {
  "file": "Wikipedia/TarskiExponentialFunctionProblem.lean",
  "about": "Open statements: tarski_exponential_function_problem.",
  "second": true
 },
 {
  "file": "Wikipedia/Mersenne.lean",
  "about": "Open statements: new_mersenne_conjecture, new_mersenne_conjecture.variants.prime, infinitely_many_mersenne_primes, lenstra_pomerance_wagstaff_conjecture, catalans_mersenne_conjecture, squarefree_mersenne_of_prime."
 },
 {
  "file": "Wikipedia/Superperfectnumbers.lean",
  "about": "Open statements: twoFivePerfect.",
  "second": true
 },
 {
  "file": "Wikipedia/MaximalPrimeGap.lean",
  "about": "Open statements: shanks_maximal_prime_gap_conjecture, shanks_maximal_prime_gap_conjecture.variants.record_indices."
 },
 {
  "file": "Wikipedia/SumOfThreeCubes.lean",
  "about": "Open statements: isSumOfThreeCubes_iff_mod_9.",
  "second": true
 },
 {
  "file": "Wikipedia/LinearArboricityConjecture.lean",
  "about": "Open statements: linear_arboricity_conjecture, linear_arboricity_conjecture.variants.regular."
 },
 {
  "file": "Wikipedia/SternPrime.lean",
  "about": "Open statements: stern_primes_finite, isSternPrime_iff, hardy_littlewood_conjecture_I, hardy_littlewood_conjecture_I_zero_allowed.",
  "second": true
 },
 {
  "file": "Wikipedia/LegendreConjecture.lean",
  "about": "Open statements: legendre_conjecture, legendre_conjecture.large_n."
 },
 {
  "file": "Wikipedia/SteinerSystem.lean",
  "about": "Open statements: large_steiner_systems.",
  "second": true
 },
 {
  "file": "Wikipedia/LebesgueUniversalCovering.lean",
  "about": "Open statements: lebesgue_universal_covering_problem."
 },
 {
  "file": "Wikipedia/SparseRuler.lean",
  "about": "Open statements: wichmann_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/LangtonsAnt.lean",
  "about": "Open statements: highway_conjecture."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q01', files })
