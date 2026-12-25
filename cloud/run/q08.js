export const meta = {
  name: 'math-swarm-q08',
  description: 'Open-problem queue, slice q08 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/80101.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/19_13.lean",
  "about": "Open statements: kourovka_19_13."
 },
 {
  "file": "OEIS/79727.lean",
  "about": "Open statements: conjecture1, conjecture2, conjecture4.",
  "second": true
 },
 {
  "file": "Kourovka/19_12.lean",
  "about": "Open statements: kourovka_19_12."
 },
 {
  "file": "OEIS/7918.lean",
  "about": "Open statements: conjecture1, conjecture2.",
  "second": true
 },
 {
  "file": "Kourovka/19_11.lean",
  "about": "Open statements: kourovka_19_11."
 },
 {
  "file": "OEIS/7908.lean",
  "about": "Open statements: infinitely_many_primes.",
  "second": true
 },
 {
  "file": "Kourovka/19_108.lean",
  "about": "Open statements: kourovka_19_108."
 },
 {
  "file": "OEIS/78729.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/18_61.lean",
  "about": "Open statements: kourovka_18_61."
 },
 {
  "file": "OEIS/78680.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/18_58.lean",
  "about": "Open statements: kourovka_18_58.parts.i, kourovka_18_58.parts.ii."
 },
 {
  "file": "OEIS/76495.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/18_4a.lean",
  "about": "Open statements: kourovka_18_4a."
 },
 {
  "file": "OEIS/7468.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/18_117.lean",
  "about": "Open statements: kourovka_18_117."
 },
 {
  "file": "OEIS/7406.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/17_69.lean",
  "about": "Open statements: kourovka_17_69."
 },
 {
  "file": "OEIS/7377.lean",
  "about": "Open statements: greatest_exponent.",
  "second": true
 },
 {
  "file": "Kourovka/17_41.lean",
  "about": "Open statements: kourovka_17_41a, kourovka_17_41b."
 },
 {
  "file": "OEIS/72200.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/17_125.lean",
  "about": "Open statements: kourovka_17_125."
 },
 {
  "file": "OEIS/71532.lean",
  "about": "Open statements: conjecture2, conjecture3, conjecture3_value.",
  "second": true
 },
 {
  "file": "Kourovka/17_120.lean",
  "about": "Open statements: kourovka_17_120."
 },
 {
  "file": "OEIS/6716.lean",
  "about": "Open statements: finite_squares.",
  "second": true
 },
 {
  "file": "Kourovka/17_118.lean",
  "about": "Open statements: kourovka_17_118."
 },
 {
  "file": "OEIS/6450.lean",
  "about": "Open statements: superprime_firoozbakht.",
  "second": true
 },
 {
  "file": "Kourovka/17_107.lean",
  "about": "Open statements: kourovka_17_107."
 },
 {
  "file": "OEIS/64413.lean",
  "about": "Open statements: above_diagonal_density.",
  "second": true
 },
 {
  "file": "Kourovka/16_4.lean",
  "about": "Open statements: kourovka_16_4."
 },
 {
  "file": "OEIS/64313.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/16_33.lean",
  "about": "Open statements: kourovka_16_33a, kourovka_16_33b, kourovka_16_33c."
 },
 {
  "file": "OEIS/63880.lean",
  "about": "Open statements: mod_216_of_a, unique_primitive_108.",
  "second": true
 },
 {
  "file": "Kourovka/11_8b.lean",
  "about": "Open statements: kourovka_11_8b, kourovka_11_8b'."
 },
 {
  "file": "OEIS/56777.lean",
  "about": "Open statements: comesFromPrimeQuadruple_of_a.",
  "second": true
 },
 {
  "file": "Kourovka/11_71.lean",
  "about": "Open statements: kourovka_11_71."
 },
 {
  "file": "OEIS/55487.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/11_56a.lean",
  "about": "Open statements: kourovka_11_56a."
 },
 {
  "file": "OEIS/5479.lean",
  "about": "Open statements: lucas_primes_ending_in_seven.",
  "second": true
 },
 {
  "file": "Kourovka/11_48.lean",
  "about": "Open statements: kourovka_11_48."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q08', files })
