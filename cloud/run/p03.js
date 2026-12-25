export const meta = {
  name: 'math-swarm-p03',
  description: 'Open-problem queue, slice p03 (13 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/241.lean",
  "about": "Erdős problem 241, database status: open, prize $100. Open statements: erdos_241, erdos_241.variants.generalization.",
  "deep": true
 },
 {
  "file": "ErdosProblems/28.lean",
  "about": "Erdős problem 28, database status: open, prize $500. Open statements: erdos_28.",
  "deep": true
 },
 {
  "file": "ErdosProblems/30.lean",
  "about": "Erdős problem 30, database status: open, prize $1000. Open statements: erdos_30, erdos_30.variants.O_one.",
  "deep": true
 },
 {
  "file": "ErdosProblems/32.lean",
  "about": "Erdős problem 32, database status: open, prize $50. Open statements: erdos_32.",
  "deep": true
 },
 {
  "file": "ErdosProblems/39.lean",
  "about": "Erdős problem 39, database status: open, prize $500. Open statements: erdos_39.",
  "deep": true
 },
 {
  "file": "ErdosProblems/40.lean",
  "about": "Erdős problem 40, database status: open, prize $500. Open statements: erdos_40, erdos_40.variants.weaker.",
  "deep": true
 },
 {
  "file": "ErdosProblems/41.lean",
  "about": "Erdős problem 41, database status: open, prize $500. Open statements: erdos_41.",
  "deep": true
 },
 {
  "file": "ErdosProblems/470.lean",
  "about": "Erdős problem 470, database status: open, prize $10. Open statements: erdos_470.parts.i, erdos_470.parts.ii.",
  "deep": true
 },
 {
  "file": "ErdosProblems/50.lean",
  "about": "Erdős problem 50, database status: open, prize $250. Open statements: erdos_50.",
  "deep": true
 },
 {
  "file": "ErdosProblems/500.lean",
  "about": "Erdős problem 500, database status: open, prize $500. Open statements: erdos_500, erdos_500.variants.turan_conjecture, erdos_500.variants.asymptotic.",
  "deep": true
 },
 {
  "file": "ErdosProblems/52.lean",
  "about": "Erdős problem 52, database status: open (Lean), prize $250. Open statements: erdos_52.",
  "deep": true
 },
 {
  "file": "ErdosProblems/552.lean",
  "about": "Erdős problem 552, database status: open, prize $100. Open statements: erdos_552.parts.i, erdos_552.parts.ii.",
  "deep": true
 },
 {
  "file": "ErdosProblems/564.lean",
  "about": "Erdős problem 564, database status: open, prize $500. Open statements: erdos_564.",
  "deep": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'p03', files })
