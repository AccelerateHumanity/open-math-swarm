export const meta = {
  name: 'math-swarm-q12',
  description: 'Open-problem queue, slice q12 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "GreensOpenProblems/86.lean",
  "about": "Open statements: green_86.",
  "second": true
 },
 {
  "file": "ErdosProblems/887.lean",
  "about": "Erdős problem 887, database status: open. Open statements: erdos_887.parts.i, erdos_887.parts.ii."
 },
 {
  "file": "GreensOpenProblems/68.lean",
  "about": "Open statements: green_68, green_68.variants.bounded_intersection, green_68.variants.f_four_little_o, green_68.variants.f_four_polynomial, green_68.variants.blocking_set.",
  "second": true
 },
 {
  "file": "ErdosProblems/886.lean",
  "about": "Erdős problem 886, database status: open. Open statements: erdos_886."
 },
 {
  "file": "GreensOpenProblems/67.lean",
  "about": "Open statements: green_67, green_67.variants.small_prime_linear.",
  "second": true
 },
 {
  "file": "ErdosProblems/885.lean",
  "about": "Erdős problem 885, database status: open. Open statements: erdos_885."
 },
 {
  "file": "GreensOpenProblems/66.lean",
  "about": "Open statements: green_66.",
  "second": true
 },
 {
  "file": "ErdosProblems/883.lean",
  "about": "Erdős problem 883, database status: open. Open statements: erdos_883.parts.i."
 },
 {
  "file": "GreensOpenProblems/65.lean",
  "about": "Open statements: green_65.",
  "second": true
 },
 {
  "file": "ErdosProblems/878.lean",
  "about": "Erdős problem 878, database status: open. Open statements: erdos_878.parts.vi."
 },
 {
  "file": "GreensOpenProblems/64.lean",
  "about": "Open statements: green_64.variants.p_sub_one.",
  "second": true
 },
 {
  "file": "ErdosProblems/876.lean",
  "about": "Erdős problem 876, database status: open. Open statements: erdos_876.parts.ii."
 },
 {
  "file": "GreensOpenProblems/62.lean",
  "about": "Open statements: green_62.",
  "second": true
 },
 {
  "file": "ErdosProblems/875.lean",
  "about": "Erdős problem 875, database status: open. Open statements: erdos_875."
 },
 {
  "file": "GreensOpenProblems/61.lean",
  "about": "Open statements: green_61.",
  "second": true
 },
 {
  "file": "ErdosProblems/873.lean",
  "about": "Erdős problem 873, database status: open. Open statements: erdos_873."
 },
 {
  "file": "GreensOpenProblems/60.lean",
  "about": "Open statements: green_60.",
  "second": true
 },
 {
  "file": "ErdosProblems/87.lean",
  "about": "Erdős problem 87, database status: open. Open statements: erdos_87.parts.i, erdos_87.parts.ii."
 },
 {
  "file": "GreensOpenProblems/59.lean",
  "about": "Open statements: green_59.",
  "second": true
 },
 {
  "file": "ErdosProblems/865.lean",
  "about": "Erdős problem 865, database status: proved (Lean). Open statements: erdos_865.variants.sos."
 },
 {
  "file": "GreensOpenProblems/56.lean",
  "about": "Open statements: green_56, green_56.variants.fixed_prime.",
  "second": true
 },
 {
  "file": "ErdosProblems/864.lean",
  "about": "Erdős problem 864, database status: open. Open statements: erdos_864."
 },
 {
  "file": "GreensOpenProblems/50.lean",
  "about": "Open statements: green_50.",
  "second": true
 },
 {
  "file": "ErdosProblems/860.lean",
  "about": "Erdős problem 860, database status: open. Open statements: erdos_860."
 },
 {
  "file": "GreensOpenProblems/5.lean",
  "about": "Open statements: green_5, green_5.variants.sl_two.",
  "second": true
 },
 {
  "file": "ErdosProblems/85.lean",
  "about": "Erdős problem 85, database status: open. Open statements: erdos_85."
 },
 {
  "file": "GreensOpenProblems/47.lean",
  "about": "Open statements: green_47.variants.finite_exceptions.",
  "second": true
 },
 {
  "file": "ErdosProblems/849.lean",
  "about": "Erdős problem 849, database status: open. Open statements: erdos_849."
 },
 {
  "file": "GreensOpenProblems/46.lean",
  "about": "Open statements: green_46.improve_lower, green_46.improve_upper_conjectured.",
  "second": true
 },
 {
  "file": "ErdosProblems/840.lean",
  "about": "Erdős problem 840, database status: open. Open statements: erdos_840."
 },
 {
  "file": "GreensOpenProblems/45.lean",
  "about": "Open statements: green_45.",
  "second": true
 },
 {
  "file": "ErdosProblems/839.lean",
  "about": "Erdős problem 839, database status: open. Open statements: erdos_839.parts.i, erdos_839.parts.ii."
 },
 {
  "file": "GreensOpenProblems/44.lean",
  "about": "Open statements: green_44.",
  "second": true
 },
 {
  "file": "ErdosProblems/838.lean",
  "about": "Erdős problem 838, database status: open. Open statements: erdos_838.parts.i, erdos_838.parts.ii."
 },
 {
  "file": "GreensOpenProblems/43.lean",
  "about": "Open statements: green_43, green_43.variants.alon_peres, green_43.variants.range_N051_N052, green_43.variants.range_N051_N052_linear, green_43.variants.general_exponent.",
  "second": true
 },
 {
  "file": "ErdosProblems/837.lean",
  "about": "Erdős problem 837, database status: open. Open statements: erdos_837."
 },
 {
  "file": "GreensOpenProblems/41.lean",
  "about": "Open statements: green_41, green_41.variants.double_exponential_bound, green_41.variants.polynomial_bound.",
  "second": true
 },
 {
  "file": "ErdosProblems/835.lean",
  "about": "Erdős problem 835, database status: verifiable. Open statements: erdos_835, erdos_835.variants.johnson, johnson_chromaticNumber."
 },
 {
  "file": "GreensOpenProblems/40.lean",
  "about": "Open statements: green_40, green_40.f_eq_one_for_all, green_40.variants.arbitrary_subsets, green_40.variants.all_n.",
  "second": true
 },
 {
  "file": "ErdosProblems/831.lean",
  "about": "Erdős problem 831, database status: open. Open statements: erdos_831."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q12', files })
