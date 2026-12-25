export const meta = {
  name: 'math-swarm-q11',
  description: 'Open-problem queue, slice q11 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/191004.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3.",
  "second": true
 },
 {
  "file": "ErdosProblems/932.lean",
  "about": "Erdős problem 932, database status: open. Open statements: erdos_932."
 },
 {
  "file": "OEIS/185636.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/931.lean",
  "about": "Erdős problem 931, database status: open. Open statements: erdos_931, erdos_931.variants.additional_condition, erdos_931.variants.exists_prime."
 },
 {
  "file": "OEIS/185150.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/930.lean",
  "about": "Erdős problem 930, database status: open. Open statements: erdos_930."
 },
 {
  "file": "OEIS/182590.lean",
  "about": "Open statements: conjecture, conjecture_lt.",
  "second": true
 },
 {
  "file": "ErdosProblems/929.lean",
  "about": "Erdős problem 929, database status: open. Open statements: erdos_929.parts.i, erdos_929.parts.ii."
 },
 {
  "file": "OEIS/182126.lean",
  "about": "Open statements: conjecture1, conjecture2, conjecture3.",
  "second": true
 },
 {
  "file": "ErdosProblems/919.lean",
  "about": "Erdős problem 919, database status: open. Open statements: erdos_919.variants.aleph_1."
 },
 {
  "file": "OEIS/113010.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/918.lean",
  "about": "Erdős problem 918, database status: not disprovable. Open statements: erdos_918.parts.i, erdos_918.parts.ii, erdos_918.variants.all_subgraphs.parts.i, erdos_918.variants.all_subgraphs.parts.ii."
 },
 {
  "file": "OEIS/111291.lean",
  "about": "Open statements: colton_conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/917.lean",
  "about": "Erdős problem 917, database status: open. Open statements: erdos_917.parts.ii, erdos_917.variants.three_dvd."
 },
 {
  "file": "OEIS/111114.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/913.lean",
  "about": "Erdős problem 913, database status: open. Open statements: erdos_913, erdos_913.variants.infinite_many_8p_sq_add_one_primes."
 },
 {
  "file": "OEIS/110475.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/912.lean",
  "about": "Erdős problem 912, database status: open. Open statements: erdos_912, erdos_912.variants.tao."
 },
 {
  "file": "OEIS/110.lean",
  "about": "Open statements: bell_not_perfect_power.",
  "second": true
 },
 {
  "file": "ErdosProblems/910.lean",
  "about": "Erdős problem 910, database status: disproved. Open statements: erdos_910.parts.i, erdos_910.parts.ii."
 },
 {
  "file": "OEIS/109909.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/91.lean",
  "about": "Erdős problem 91, database status: open. Open statements: erdos_91."
 },
 {
  "file": "OEIS/109845.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/902.lean",
  "about": "Erdős problem 902, database status: open. Open statements: erdos_902."
 },
 {
  "file": "OEIS/108866.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/901.lean",
  "about": "Erdős problem 901, database status: open. Open statements: erdos_901."
 },
 {
  "file": "OEIS/100800.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/9.lean",
  "about": "Erdős problem 9, database status: open. Open statements: erdos_9."
 },
 {
  "file": "OEIS/100474.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/897.lean",
  "about": "Erdős problem 897, database status: disproved (Lean). Open statements: erdos_897.variants.parts.i, erdos_897.variants.parts.ii."
 },
 {
  "file": "Millennium/RiemannHypothesis.lean",
  "about": "Open statements: extended_riemann_hypothesis.",
  "second": true
 },
 {
  "file": "ErdosProblems/893.lean",
  "about": "Erdős problem 893, database status: open. Open statements: erdos_893."
 },
 {
  "file": "Millennium/PvsNP.lean",
  "about": "Open statements: P_ne_NP.",
  "second": true
 },
 {
  "file": "ErdosProblems/891.lean",
  "about": "Erdős problem 891, database status: open. Open statements: erdos_891, erdos_891.variants.case_k_2."
 },
 {
  "file": "Millennium/Poincare.lean",
  "about": "Open statements: poincare_conjecture.variants.smooth_other_cases.",
  "second": true
 },
 {
  "file": "ErdosProblems/890.lean",
  "about": "Erdős problem 890, database status: open. Open statements: erdos_890.parts.a, erdos_890.parts.b."
 },
 {
  "file": "LittProblems/1.lean",
  "about": "Open statements: lam_litt.variants.omega_integrality_implies_algebraicity, lam_litt.variants.integrality_implies_algebraicity.",
  "second": true
 },
 {
  "file": "ErdosProblems/89.lean",
  "about": "Erdős problem 89, database status: open, prize $500. Open statements: erdos_89."
 },
 {
  "file": "GreensOpenProblems/96.lean",
  "about": "Open statements: green_96, green_96.variants.finite_union_independent.",
  "second": true
 },
 {
  "file": "ErdosProblems/889.lean",
  "about": "Erdős problem 889, database status: open. Open statements: erdos_889, erdos_889.variants.general, erdos_889.variants.v1_eq_1_finite."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q11', files })
