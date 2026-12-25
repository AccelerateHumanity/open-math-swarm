export const meta = {
  name: 'math-swarm-q10',
  description: 'Open-problem queue, slice q10 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/238224.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/25.lean",
  "about": "Open statements: green_25, green_25.lower."
 },
 {
  "file": "OEIS/237720.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/24.lean",
  "about": "Open statements: green_24, conjecture."
 },
 {
  "file": "OEIS/237578.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/22.lean",
  "about": "Open statements: green_22."
 },
 {
  "file": "OEIS/230718.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/16.lean",
  "about": "Open statements: green_16, zhao_question."
 },
 {
  "file": "OEIS/230507.lean",
  "about": "Open statements: conjecture_1, conjecture_2.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/13.lean",
  "about": "Open statements: green_13, green_13.variants.some_exponent, green_13.variants.symmetricColouringConjecture."
 },
 {
  "file": "OEIS/230241.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/12.lean",
  "about": "Open statements: green_12."
 },
 {
  "file": "OEIS/230022.lean",
  "about": "Open statements: conjecture_1, conjecture_2.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/100.lean",
  "about": "Open statements: green_100.variants.higman_isSofic, green_100.variants.higman_isHyperlinear."
 },
 {
  "file": "OEIS/229969.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3a, conjecture_3b, conjecture_4, conjecture_5a, conjecture_5b.",
  "second": true
 },
 {
  "file": "ErdosProblems/982.lean",
  "about": "Erdős problem 982, database status: falsifiable. Open statements: erdos_982."
 },
 {
  "file": "OEIS/229232.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4, conjecture_5.",
  "second": true
 },
 {
  "file": "ErdosProblems/98.lean",
  "about": "Erdős problem 98, database status: open. Open statements: erdos_98."
 },
 {
  "file": "OEIS/228425.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4, conjecture_5.",
  "second": true
 },
 {
  "file": "ErdosProblems/979.lean",
  "about": "Erdős problem 979, database status: open. Open statements: erdos_979."
 },
 {
  "file": "OEIS/224748.lean",
  "about": "Open statements: kamenetsky_conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/977.lean",
  "about": "Erdős problem 977, database status: proved (Lean). Open statements: erdos_977.variants.factorial."
 },
 {
  "file": "OEIS/224.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/976.lean",
  "about": "Erdős problem 976, database status: open. Open statements: erdos_976, erdos_976.parts.i, erdos_976.parts.ii."
 },
 {
  "file": "OEIS/217785.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4.",
  "second": true
 },
 {
  "file": "ErdosProblems/975.lean",
  "about": "Erdős problem 975, database status: open. Open statements: erdos_975."
 },
 {
  "file": "OEIS/217703.lean",
  "about": "Open statements: conjecture_1.",
  "second": true
 },
 {
  "file": "ErdosProblems/972.lean",
  "about": "Erdős problem 972, database status: open. Open statements: erdos_972."
 },
 {
  "file": "OEIS/217317.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/971.lean",
  "about": "Erdős problem 971, database status: open. Open statements: erdos_971."
 },
 {
  "file": "OEIS/216265.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/969.lean",
  "about": "Erdős problem 969, database status: open. Open statements: erdos_969."
 },
 {
  "file": "OEIS/214560.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/936.lean",
  "about": "Erdős problem 936, database status: open. Open statements: erdos_936.variants.two_pow_add_one, erdos_936.variants.two_pow_sub_one, erdos_936.variants.factorial_add_one, erdos_936.variants.factorial_sub_one."
 },
 {
  "file": "OEIS/214497.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/935.lean",
  "about": "Erdős problem 935, database status: open (Lean). Open statements: erdos_935.parts.i, erdos_935.parts.iii."
 },
 {
  "file": "OEIS/196697.lean",
  "about": "Open statements: conjecture_1, conjecture_2.",
  "second": true
 },
 {
  "file": "ErdosProblems/934.lean",
  "about": "Erdős problem 934, database status: open. Open statements: erdos_934."
 },
 {
  "file": "OEIS/195441.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "ErdosProblems/933.lean",
  "about": "Erdős problem 933, database status: open. Open statements: erdos_933."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q10', files })
