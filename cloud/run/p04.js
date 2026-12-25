export const meta = {
  name: 'math-swarm-p04',
  description: 'Open-problem queue, slice p04 (13 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/588.lean",
  "about": "Erdős problem 588, database status: open (Lean), prize $100. Open statements: erdos_588.",
  "deep": true
 },
 {
  "file": "ErdosProblems/592.lean",
  "about": "Erdős problem 592, database status: open, prize $1000. Open statements: erdos_592.",
  "deep": true
 },
 {
  "file": "ErdosProblems/595.lean",
  "about": "Erdős problem 595, database status: not disprovable, prize $250. Open statements: erdos_595.",
  "deep": true
 },
 {
  "file": "ErdosProblems/601.lean",
  "about": "Erdős problem 601, database status: not provable, prize $500. Open statements: erdos_601, erdos_601.variants.universal, omega_1_omega_plus_2.",
  "deep": true
 },
 {
  "file": "ErdosProblems/604.lean",
  "about": "Erdős problem 604, database status: open (Lean), prize $500. Open statements: erdos_604.variants.sqrt_log, erdos_604.variants.average.",
  "deep": true
 },
 {
  "file": "ErdosProblems/634.lean",
  "about": "Erdős problem 634, database status: open, prize $25. Open statements: erdos_634.",
  "deep": true
 },
 {
  "file": "ErdosProblems/64.lean",
  "about": "Erdős problem 64, database status: falsifiable, prize $1000. Open statements: erdos_64.",
  "deep": true
 },
 {
  "file": "ErdosProblems/647.lean",
  "about": "Erdős problem 647, database status: verifiable, prize £25. Open statements: erdos_647, erdos_647.variants.lim, erdos_647.variants.infinite.",
  "deep": true
 },
 {
  "file": "ErdosProblems/66.lean",
  "about": "Erdős problem 66, database status: open, prize $500. Open statements: erdos_66.",
  "deep": true
 },
 {
  "file": "ErdosProblems/661.lean",
  "about": "Erdős problem 661, database status: open, prize $50. Open statements: erdos_661, erdos_661.variants.little_o_distinct_distances.",
  "deep": true
 },
 {
  "file": "ErdosProblems/687.lean",
  "about": "Erdős problem 687, database status: open, prize $1000. Open statements: erdos_687.parts.i, erdos_687.parts.iii, erdos_687.variants.maier_pomerance.",
  "deep": true
 },
 {
  "file": "ErdosProblems/7.lean",
  "about": "Erdős problem 7, database status: verifiable, prize $25. Open statements: erdos_7.",
  "deep": true
 },
 {
  "file": "ErdosProblems/710.lean",
  "about": "Erdős problem 710, database status: open, prize ₹2000. Open statements: erdos_710.",
  "deep": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'p04', files })
