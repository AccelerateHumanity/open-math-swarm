export const meta = {
  name: 'math-swarm-p01',
  description: 'Open-problem queue, slice p01 (13 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/101.lean",
  "about": "Erdős problem 101, database status: open, prize $100. Open statements: erdos_101.",
  "deep": true
 },
 {
  "file": "ErdosProblems/1029.lean",
  "about": "Erdős problem 1029, database status: open, prize $100. Open statements: erdos_1029.",
  "deep": true
 },
 {
  "file": "ErdosProblems/104.lean",
  "about": "Erdős problem 104, database status: open, prize $100. Open statements: erdos_104.",
  "deep": true
 },
 {
  "file": "ErdosProblems/1052.lean",
  "about": "Erdős problem 1052, database status: open, prize $10. Open statements: erdos_1052.",
  "deep": true
 },
 {
  "file": "ErdosProblems/107.lean",
  "about": "Erdős problem 107, database status: falsifiable, prize $500. Open statements: erdos_107.",
  "deep": true
 },
 {
  "file": "ErdosProblems/1135.lean",
  "about": "Erdős problem 1135, database status: open, prize $500. Open statements: erdos_1135.",
  "deep": true
 },
 {
  "file": "ErdosProblems/114.lean",
  "about": "Erdős problem 114, database status: falsifiable, prize $250. Open statements: erdos_114.",
  "deep": true
 },
 {
  "file": "ErdosProblems/1191.lean",
  "about": "Erdős problem 1191, database status: open, prize $1000. Open statements: erdos_1191.parts.i, erdos_1191.parts.ii.",
  "deep": true
 },
 {
  "file": "ErdosProblems/120.lean",
  "about": "Erdős problem 120, database status: open, prize $100. Open statements: erdos_120.",
  "deep": true
 },
 {
  "file": "ErdosProblems/123.lean",
  "about": "Erdős problem 123, database status: proved (Lean), prize $250. Open statements: erdos_123.variants.powers_2_3_5_snug.",
  "deep": true
 },
 {
  "file": "ErdosProblems/126.lean",
  "about": "Erdős problem 126, database status: proved (Lean), prize $250. Open statements: erdos_126.variants.isLittleO.",
  "deep": true
 },
 {
  "file": "ErdosProblems/128.lean",
  "about": "Erdős problem 128, database status: falsifiable, prize $250. Open statements: erdos_128.",
  "deep": true
 },
 {
  "file": "ErdosProblems/13.lean",
  "about": "Erdős problem 13, database status: proved (Lean), prize $100. Open statements: erdos_13.variants.general.",
  "deep": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'p01', files })
