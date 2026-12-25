export const meta = {
  name: 'math-swarm-q06',
  description: 'Open-problem queue, slice q06 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/DensityHypothesis.lean",
  "about": "Open statements: density_hypothesis_zeta_zeros.",
  "second": true
 },
 {
  "file": "OEIS/259667.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Wikipedia/DedekindNumber.lean",
  "about": "Open statements: M_eq, Dedekind_10.",
  "second": true
 },
 {
  "file": "OEIS/256544.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/ClassNumberProblem.lean",
  "about": "Open statements: class_number_problem.",
  "second": true
 },
 {
  "file": "OEIS/255916.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3."
 },
 {
  "file": "Wikipedia/ChowlaLiouvilleConjecture.lean",
  "about": "Open statements: chowla_liouville_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/237657.lean",
  "about": "Open statements: conjecture_1."
 },
 {
  "file": "Wikipedia/ChebyshevBias.lean",
  "about": "Open statements: rubinstein_sarnak_unconditional_chebyshev_bias, rubinstein_sarnak_unconditional_chebyshev_bias.variants.general_modulus.",
  "second": true
 },
 {
  "file": "OEIS/237531.lean",
  "about": "Open statements: totient_between_twin_primes."
 },
 {
  "file": "Wikipedia/Catalan.lean",
  "about": "Open statements: pillais_conjecture, lebesgue_nagell.",
  "second": true
 },
 {
  "file": "OEIS/237413.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/CarmichaelTotient.lean",
  "about": "Open statements: charmichaelTotient.",
  "second": true
 },
 {
  "file": "OEIS/231830.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/Buchi.lean",
  "about": "Open statements: buchi_problem, buchi_problem_M5.",
  "second": true
 },
 {
  "file": "OEIS/231577.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/BrocardConjecture.lean",
  "about": "Open statements: brocard_conjecture, brocard_conjecture.large_n.",
  "second": true
 },
 {
  "file": "OEIS/231201.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/BetrothedNumbers.lean",
  "about": "Open statements: same_parity_betrothed, infinitely_many_betrothed.",
  "second": true
 },
 {
  "file": "OEIS/228828.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/BealConjecture.lean",
  "about": "Open statements: beal_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/228624.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Wikipedia/BatemanHornConjecture.lean",
  "about": "Open statements: bateman_horn_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/228623.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/BalancedPrimes.lean",
  "about": "Open statements: balanced_primes, balanced_primes_order.",
  "second": true
 },
 {
  "file": "OEIS/228591.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/ArtinPrimitiveRootsConjecture.lean",
  "about": "Open statements: artin_primitive_roots.parts.i, artin_primitive_roots.parts.ii, artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one, artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.",
  "second": true
 },
 {
  "file": "OEIS/228552.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/Andrica.lean",
  "about": "Open statements: andrica_conjecture, andrica_conjecture.large_n.",
  "second": true
 },
 {
  "file": "OEIS/227923.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4."
 },
 {
  "file": "Wikipedia/AmicableNumbers.lean",
  "about": "Open statements: relatively_prime_amicable, infinitely_many_amicable, opposite_parity_amicable.",
  "second": true
 },
 {
  "file": "OEIS/218585.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Wikipedia/AlspachConjecture.lean",
  "about": "Open statements: alspach_conjecture.variants.oberwolfach.",
  "second": true
 },
 {
  "file": "OEIS/215926.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Wikipedia/AlmostPerfectNumbers.lean",
  "about": "Open statements: exists_almost_perfect_not_power_of_two.",
  "second": true
 },
 {
  "file": "OEIS/212844.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Wikipedia/AlbertCyclicityProblem.lean",
  "about": "Open statements: albert_cyclicity_problem, albert_cyclicity_problem.variants.char_zero.",
  "second": true
 },
 {
  "file": "OEIS/212496.lean",
  "about": "Open statements: conjecture_3, conjecture_6."
 },
 {
  "file": "Wikipedia/Agrawal.lean",
  "about": "Open statements: agrawal_conjecture, agrawal_conjecture.variants.popovych.",
  "second": true
 },
 {
  "file": "OEIS/210186.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q06', files })
