export const meta = {
  name: 'math-swarm-q04',
  description: 'Open-problem queue, slice q04 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/Mahler32.lean",
  "about": "Open statements: mahler_conjecture.",
  "second": true
 },
 {
  "file": "Paper/DeGiorgi.lean",
  "about": "Open statements: DeGiorgi_le_eight, DeGiorgi_four, DeGiorgi_five, DeGiorgi_six, DeGiorgi_seven, DeGiorgi_eight."
 },
 {
  "file": "Wikipedia/MagicSquares.lean",
  "about": "Open statements: exists_magic_square_squares, exists_semi_magic_square_cubes.",
  "second": true
 },
 {
  "file": "Paper/CubicalGridTriangles.lean",
  "about": "Open statements: normalized_count_has_limit."
 },
 {
  "file": "Wikipedia/LychrelNumbers.lean",
  "about": "Open statements: no_lychrel_numbers_base10, isLychrel10_196.",
  "second": true
 },
 {
  "file": "Paper/ConjugacyClassSizes.lean",
  "about": "Open statements: conjClassSizes_iff_sym_three."
 },
 {
  "file": "Wikipedia/LovaszPlummerConjecture.lean",
  "about": "Open statements: sheehan_conjecture.",
  "second": true
 },
 {
  "file": "Paper/ChowlaNonvanishingConjecture.lean",
  "about": "Open statements: chowla_nonvanishing_conjecture."
 },
 {
  "file": "Wikipedia/LogRankConjecture.lean",
  "about": "Open statements: log_rank_conjecture.",
  "second": true
 },
 {
  "file": "Paper/CatchUpConjecture.lean",
  "about": "Open statements: value_of_even_mul_succ_self_div_two."
 },
 {
  "file": "Wikipedia/LocalUniformization.lean",
  "about": "Open statements: local_uniformization.",
  "second": true
 },
 {
  "file": "Paper/CasasAlvero.lean",
  "about": "Open statements: casas_alvero_conjecture."
 },
 {
  "file": "Wikipedia/LittlewoodConjecture.lean",
  "about": "Open statements: littlewood_conjecture, padic_littlewood_conjecture.",
  "second": true
 },
 {
  "file": "Paper/CardinalityLindelof.lean",
  "about": "Open statements: HasGδSingletons.lindelof_card."
 },
 {
  "file": "Wikipedia/LinearizationConjecture.lean",
  "about": "Open statements: linearization_conjecture.",
  "second": true
 },
 {
  "file": "Paper/BurningNumberConjecture.lean",
  "about": "Open statements: burning_number_conjecture."
 },
 {
  "file": "Wikipedia/LeylandPrime.lean",
  "about": "Open statements: infinite_leyland_primes.",
  "second": true
 },
 {
  "file": "Paper/BollobasEldridgeCatlinConjecture.lean",
  "about": "Open statements: bollobas_eldridge_catlin_conjecture."
 },
 {
  "file": "Wikipedia/Lemoine.lean",
  "about": "Open statements: lemoine_conjecture, lemoine_conjecture_extension, sun_prime_add_pronic_conjecture.",
  "second": true
 },
 {
  "file": "Paper/BerryTaborLevelSpacingConjecture.lean",
  "about": "Open statements: berry_tabor_level_spacing_conjecture."
 },
 {
  "file": "Wikipedia/LeinsterGroup.lean",
  "about": "Open statements: infinitely_many_leinster_groups.",
  "second": true
 },
 {
  "file": "Paper/BergmanToeplitzZeroProductProblem.lean",
  "about": "Open statements: bergman_toeplitz_zero_product_problem."
 },
 {
  "file": "Wikipedia/LehmerTotient.lean",
  "about": "Open statements: lehmer_totient.",
  "second": true
 },
 {
  "file": "Other/PentagonProblem.lean",
  "about": "Open statements: pentagon_problem, pentagon_problem.variants.petersen."
 },
 {
  "file": "Wikipedia/LehmerMahlerMeasureProblem.lean",
  "about": "Open statements: lehmer_mahler_measure_problem, lehmer_mahler_measure_problem.variants.best.",
  "second": true
 },
 {
  "file": "Other/LovaszPathRemoval.lean",
  "about": "Open statements: lovasz_path_removal, lovasz_path_removal.variants.not_induced."
 },
 {
  "file": "Wikipedia/IntegerFactorization.lean",
  "about": "Open statements: isPolyTime_primeFactorsList.",
  "second": true
 },
 {
  "file": "Other/KahnPermanentConjecture.lean",
  "about": "Open statements: kahn_permanent_conjecture, kahn_permanent_conjecture.variants.two_matrices."
 },
 {
  "file": "Wikipedia/HyperperfectNumber.lean",
  "about": "Open statements: mccranie_odd_hyperperfect_conjecture, minoli_bear_hyperperfect_conjecture, infinitely_many_hyperperfect_numbers.",
  "second": true
 },
 {
  "file": "Other/FleischnerUniquelyHamiltonian.lean",
  "about": "Open statements: fleischner_conjecture."
 },
 {
  "file": "Wikipedia/HasseWeil.lean",
  "about": "Open statements: exists_hasMeromorphicContinuation, exists_hasAnalyticContinuation.",
  "second": true
 },
 {
  "file": "OptimizationConstants/6a.lean",
  "about": "Open statements: c6a_eq_half, c6a_upper_bound_improved, c6a_lower_bound_improved."
 },
 {
  "file": "Wikipedia/HardyLittlewood.lean",
  "about": "Open statements: first_hardy_littlewood_conjecture, second_hardy_littlewood_conjecture.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/38.lean",
  "about": "Open statements: ppt_squared_conjecture.variants.dim_four."
 },
 {
  "file": "Wikipedia/HappyBase.lean",
  "about": "Open statements: happy_bases.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/35.lean",
  "about": "Open statements: ame_8_4_open, ame_8_6_open, ame_8_10_open, ame_10_6_open, ame_10_10_open, ame_11_3_open, ame_11_6_open, ame_12_6_open, ame_12_10_open, oqp_35."
 },
 {
  "file": "Wikipedia/Hall.lean",
  "about": "Open statements: hall_conjecture, weak_hall_conjecture.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/34.lean",
  "about": "Open statements: oqp_34.variants.three_settings_two_outcomes, oqp_34.variants.two_settings_three_outcomes."
 },
 {
  "file": "Wikipedia/HajosConjecture.lean",
  "about": "Open statements: hajos_conjecture.variants.five_six.",
  "second": true
 },
 {
  "file": "OpenQuantumProblems/23.lean",
  "about": "Open statements: hasSICPOVM_56, hasSICPOVM_58, hasSICPOVM_59, hasSICPOVM_60, hasSICPOVM_64, hasSICPOVM_68, hasSICPOVM_69, hasSICPOVM_70, hasSICPOVM_71, hasSICPOVM_72, hasSICPOVM_75, sicPOVMs."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q04', files })
