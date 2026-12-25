export const meta = {
  name: 'math-swarm-q07',
  description: 'Open-problem queue, slice q07 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Wikipedia/AgohGiuga.lean",
  "about": "Open statements: agoh_giuga, agoh_giuga.variants.giuga.",
  "second": true
 },
 {
  "file": "OEIS/208425.lean",
  "about": "Open statements: conjecture_2, conjecture_3."
 },
 {
  "file": "Wikipedia/ABC.lean",
  "about": "Open statements: abc, abc.variants.lt_constant_mul, abc.variants.quality.",
  "second": true
 },
 {
  "file": "OEIS/197630.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Other/WoodallConjecture.lean",
  "about": "Open statements: woodall_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/196698.lean",
  "about": "Open statements: conjecture_1, conjecture_2."
 },
 {
  "file": "Other/ThreePrimitiveRoot.lean",
  "about": "Open statements: three_primitive_root, three_primitive_root.variants.not_qth_power_residue.",
  "second": true
 },
 {
  "file": "OEIS/190969.lean",
  "about": "Open statements: conjecture_1."
 },
 {
  "file": "Other/SymbolLengthMilnorKTheory.lean",
  "about": "Open statements: symbol_length_problem, symbol_length_problem.variants.bounded, symbol_length_problem.variants.uniform, symbol_length_problem.variants.degree_two_isLeast.",
  "second": true
 },
 {
  "file": "OEIS/189409.lean",
  "about": "Open statements: conjecture_2."
 },
 {
  "file": "Other/SmarandacheWellinPrime.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "OEIS/187759.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Other/GraphEmbedding.lean",
  "about": "Open statements: graph_embedding_conjecture.",
  "second": true
 },
 {
  "file": "OEIS/110854.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "Other/EvenOddLatinSquares.lean",
  "about": "Open statements: alon_tarsi, alon_tarsi.variants.const_diag.",
  "second": true
 },
 {
  "file": "OEIS/110835.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OptimizationConstants/7b.lean",
  "about": "Open statements: c7b_lower_bound_improved, c7b_upper_bound_improved.",
  "second": true
 },
 {
  "file": "OEIS/110566.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OptimizationConstants/14.lean",
  "about": "Open statements: c14_lower_bound_improved, c14_upper_bound_improved, c14_le_20.",
  "second": true
 },
 {
  "file": "OEIS/109908.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OEIS/98550.lean",
  "about": "Open statements: below_diagonal_density.",
  "second": true
 },
 {
  "file": "OEIS/109905.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OEIS/96535.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "OEIS/108301.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OEIS/95017.lean",
  "about": "Open statements: lesser_twin_in_each_interval.",
  "second": true
 },
 {
  "file": "OEIS/108129.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OEIS/945.lean",
  "about": "Open statements: every_prime_occurs.",
  "second": true
 },
 {
  "file": "OEIS/107247.lean",
  "about": "Open statements: conjecture."
 },
 {
  "file": "OEIS/93818.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Millennium/BSD.lean",
  "about": "Open statements: weakBSD, strongBSD, weakBSD, strongBSD."
 },
 {
  "file": "OEIS/87571.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Mathoverflow/75792.lean",
  "about": "Open statements: complexity_two_pow."
 },
 {
  "file": "OEIS/87455.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Mathoverflow/17560.lean",
  "about": "Open statements: mathoverflow_17560."
 },
 {
  "file": "OEIS/86766.lean",
  "about": "Open statements: conjecture1, conjecture3.",
  "second": true
 },
 {
  "file": "Mathoverflow/132687.lean",
  "about": "Open statements: mathoverflow_132687."
 },
 {
  "file": "OEIS/81091.lean",
  "about": "Open statements: conjectureA81091.",
  "second": true
 },
 {
  "file": "Kourovka/19_78.lean",
  "about": "Open statements: kourovka_19_78."
 },
 {
  "file": "OEIS/80326.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/19_34.lean",
  "about": "Open statements: kourovka_19_34."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q07', files })
