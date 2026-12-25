export const meta = {
  name: 'math-swarm-p02',
  description: 'Open-problem queue, slice p02 (13 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/132.lean",
  "about": "Erdős problem 132, database status: open (Lean), prize $100. Open statements: erdos_132.parts.i, erdos_132.parts.ii, erdos_132.variants.second_distance, erdos_132.variants.polynomial_count.",
  "deep": true
 },
 {
  "file": "ErdosProblems/138.lean",
  "about": "Erdős problem 138, database status: open (Lean), prize $500. Open statements: erdos_138.variants.quotient.",
  "deep": true
 },
 {
  "file": "ErdosProblems/142.lean",
  "about": "Erdős problem 142, database status: open, prize $10000. Open statements: erdos_142, erdos_142.variants.lower, erdos_142.variants.isTheta, erdos_142.variants.three.",
  "deep": true
 },
 {
  "file": "ErdosProblems/143.lean",
  "about": "Erdős problem 143, database status: solved, prize $500. Open statements: erdos_143.parts.ii, erdos_143.variants.behrend_bound.",
  "deep": true
 },
 {
  "file": "ErdosProblems/147.lean",
  "about": "Erdős problem 147, database status: disproved (Lean), prize $500. Open statements: erdos_147.variants.janzer_conjecture.",
  "deep": true
 },
 {
  "file": "ErdosProblems/159.lean",
  "about": "Erdős problem 159, database status: open, prize $100. Open statements: erdos_159.",
  "deep": true
 },
 {
  "file": "ErdosProblems/161.lean",
  "about": "Erdős problem 161, database status: open, prize $500. Open statements: erdos_161.parts.i.",
  "deep": true
 },
 {
  "file": "ErdosProblems/165.lean",
  "about": "Erdős problem 165, database status: open, prize $250. Open statements: erdos_165, erdos_165.variants.conjecture, erdos_165.variants.limit_exists.",
  "deep": true
 },
 {
  "file": "ErdosProblems/18.lean",
  "about": "Erdős problem 18, database status: open, prize $250. Open statements: erdos_18a, erdos_18b, erdos_18c.",
  "deep": true
 },
 {
  "file": "ErdosProblems/19.lean",
  "about": "Erdős problem 19, database status: decidable, prize $500. Open statements: erdos_19.",
  "deep": true
 },
 {
  "file": "ErdosProblems/20.lean",
  "about": "Erdős problem 20, database status: open, prize $1000. Open statements: erdos_20.",
  "deep": true
 },
 {
  "file": "ErdosProblems/21.lean",
  "about": "Erdős problem 21, database status: proved (Lean), prize $500. Open statements: erdos_21.variants.three_n.",
  "deep": true
 },
 {
  "file": "ErdosProblems/211.lean",
  "about": "Erdős problem 211, database status: proved (Lean), prize $100. Open statements: erdos_211.variants.one_sixth.",
  "deep": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'p02', files })
