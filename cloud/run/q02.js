export const meta = {
  name: 'math-swarm-q02',
  description: 'Open-problem queue, slice q02 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/SophieGermainDensity.lean",
  "about": "Open statements: sophie_germain_asymptotic.",
  "second": true
 },
 {
  "file": "Wikipedia/GyarfasSumnerConjecture.lean",
  "about": "Open statements: gyarfas_sumner_conjecture."
 },
 {
  "file": "Wikipedia/SolitaryNumber.lean",
  "about": "Open statements: is_ten_solitary, infinite_club_exists.",
  "second": true
 },
 {
  "file": "Wikipedia/GoodmanConjecture.lean",
  "about": "Open statements: goodman_conjecture."
 },
 {
  "file": "Wikipedia/SnakeInTheBox.lean",
  "about": "Open statements: snake_dim_nine.",
  "second": true
 },
 {
  "file": "Wikipedia/GoldbachConjecture.lean",
  "about": "Open statements: goldbach, extended_goldbach."
 },
 {
  "file": "Wikipedia/SmithNumber.lean",
  "about": "Open statements: infinite_smith_brothers.",
  "second": true
 },
 {
  "file": "Wikipedia/Gilbreath.lean",
  "about": "Open statements: gilbreath_conjecture."
 },
 {
  "file": "Wikipedia/SmallCohenMacaulayModules.lean",
  "about": "Open statements: exists_isSmallCohenMacaulay.",
  "second": true
 },
 {
  "file": "Wikipedia/GeodeticGraph.lean",
  "about": "Open statements: strongly_regular_geodetic_infinite, strongly_regular_geodetic_not_moore."
 },
 {
  "file": "Wikipedia/SkewesNumber.lean",
  "about": "Open statements: skewes_number, skewes_number.variants.no_crossover_below_known_region.",
  "second": true
 },
 {
  "file": "Wikipedia/GaussCircleProblem.lean",
  "about": "Open statements: error_isBigO."
 },
 {
  "file": "Wikipedia/SierpinskiNumber.lean",
  "about": "Open statements: selfridge_conjecture, prime_sierpinski_problem, extended_sierpinski_problem.",
  "second": true
 },
 {
  "file": "Wikipedia/GapConjecture.lean",
  "about": "Open statements: gap_conjecture."
 },
 {
  "file": "Wikipedia/SierpinskiEgyptianFractionConjecture.lean",
  "about": "Open statements: sierpinski_egyptian_fraction_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/Euclid.lean",
  "about": "Open statements: infinite_prime_euclid_numbers, euclid_numbers_are_square_free."
 },
 {
  "file": "Wikipedia/ShubSmaleTauConjecture.lean",
  "about": "Open statements: shub_smale_tau_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/EternalDomination.lean",
  "about": "Open statements: eternal_domination_boxProd."
 },
 {
  "file": "Wikipedia/SerreMultiplicityConjectures.lean",
  "about": "Open statements: intersectionMultiplicity_pos, intersectionMultiplicity_pos_quotient.",
  "second": true
 },
 {
  "file": "Wikipedia/Dickson.lean",
  "about": "Open statements: dickson_conjecture, generalized_twin_primes, infinite_safe_primes, infinite_cousin_primes, infinite_sexy_primes."
 },
 {
  "file": "Wikipedia/Selfridge.lean",
  "about": "Open statements: selfridge_conjecture, selfridge_seq_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/DiameterSimpleFiniteGroups.lean",
  "about": "Open statements: babai_seress_conjecture_alternating, babai_seress_conjecture."
 },
 {
  "file": "Wikipedia/SelfAvoidingWalk.lean",
  "about": "Open statements: self_avoiding_walk_closed_form, connectiveConstant_integerLattice, saw_critical_exponent, saw_critical_exponent_dim_four, saw_universality, cN_two_eighty.",
  "second": true
 },
 {
  "file": "Wikipedia/DeterminantalConjecture.lean",
  "about": "Open statements: determinantal_conjecture."
 },
 {
  "file": "Wikipedia/Schinzel.lean",
  "about": "Open statements: schinzel_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/ButsonHadamardMatrix.lean",
  "about": "Open statements: butson_hadamard_fourth_roots_conjecture."
 },
 {
  "file": "Wikipedia/Schanuel.lean",
  "about": "Open statements: schanuel_conjecture.",
  "second": true
 },
 {
  "file": "Wikipedia/BusyBeaver.lean",
  "about": "Open statements: BB_6."
 },
 {
  "file": "Wikipedia/RuthAaronPair.lean",
  "about": "Open statements: ruth_aaron_pairs_infinite, ruth_aaron_pairs_infinite.variants.multiplicity.",
  "second": true
 },
 {
  "file": "Wikipedia/Bunyakovsky.lean",
  "about": "Open statements: bunyakovsky_conjecture."
 },
 {
  "file": "Wikipedia/RudinsConjecture.lean",
  "about": "Open statements: rudins_conjecture, rudins_conjecture_strong, rudins_conjecture_unique.",
  "second": true
 },
 {
  "file": "Wikipedia/BorsukConjecture.lean",
  "about": "Open statements: borsuk_conjecture.four."
 },
 {
  "file": "Wikipedia/RowlandSequence.lean",
  "about": "Open statements: rowland_generates_all_odd_primes.",
  "second": true
 },
 {
  "file": "Wikipedia/AndrewsCurtis.lean",
  "about": "Open statements: andrews_curtis_conjecture."
 },
 {
  "file": "Wikipedia/RiemannZetaValues.lean",
  "about": "Open statements: irrational_seven, irrational_nine, irrational_eleven, irrational_odd, transcendental_three.",
  "second": true
 },
 {
  "file": "Paper/ZagierMZV.lean",
  "about": "Open statements: zagier_conjecture."
 },
 {
  "file": "Wikipedia/ResolutionOfSingularities.lean",
  "about": "Open statements: resolution_of_singularities.",
  "second": true
 },
 {
  "file": "Paper/WeaklyFirstCountable.lean",
  "about": "Open statements: existsWeaklyFirstCountableCompactBig, existsWeaklyFirstCountableCompactNotFirstCountable, cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber."
 },
 {
  "file": "Wikipedia/RepunitPrime.lean",
  "about": "Open statements: infinitely_many_repunit_primes.",
  "second": true
 },
 {
  "file": "Paper/UnitaryOrbitAmplification.lean",
  "about": "Open statements: unitary_orbit_amplification."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q02', files })
