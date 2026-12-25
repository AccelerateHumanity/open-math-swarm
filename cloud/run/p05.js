export const meta = {
  name: 'math-swarm-p05',
  description: 'Open-problem queue, slice p05 (9 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/711.lean",
  "about": "Erdős problem 711, database status: open, prize ₹1000. Open statements: erdos_711.parts.i.",
  "deep": true
 },
 {
  "file": "ErdosProblems/712.lean",
  "about": "Erdős problem 712, database status: open, prize $500. Open statements: erdos_712.",
  "deep": true
 },
 {
  "file": "ErdosProblems/713.lean",
  "about": "Erdős problem 713, database status: open, prize $500. Open statements: erdos_713.parts.i, erdos_713.parts.ii.",
  "deep": true
 },
 {
  "file": "ErdosProblems/74.lean",
  "about": "Erdős problem 74, database status: disproved (Lean), prize $500. Open statements: erdos_74.variants.sqrt.",
  "deep": true
 },
 {
  "file": "ErdosProblems/77.lean",
  "about": "Erdős problem 77, database status: open, prize $250. Open statements: erdos_77.",
  "deep": true
 },
 {
  "file": "ErdosProblems/78.lean",
  "about": "Erdős problem 78, database status: open, prize $100. Open statements: erdos_78, erdos_78.variants.strongly_explicit.",
  "deep": true
 },
 {
  "file": "ErdosProblems/86.lean",
  "about": "Erdős problem 86, database status: open, prize $100. Open statements: erdos_86.",
  "deep": true
 },
 {
  "file": "ErdosProblems/94.lean",
  "about": "Erdős problem 94, database status: proved (Lean), prize £25. Open statements: erdos_94.variants.regular_ngon.",
  "deep": true
 },
 {
  "file": "ErdosProblems/99.lean",
  "about": "Erdős problem 99, database status: open, prize $100. Open statements: erdos_99.",
  "deep": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'p05', files })
