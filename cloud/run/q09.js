export const meta = {
  name: 'math-swarm-q09',
  description: 'Open-problem queue, slice q09 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/54767.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/11_17b.lean",
  "about": "Open statements: kourovka_11_17b."
 },
 {
  "file": "OEIS/5258.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "Kourovka/11_127.lean",
  "about": "Open statements: kourovka_11_127."
 },
 {
  "file": "OEIS/51903.lean",
  "about": "Open statements: conjecture1.",
  "second": true
 },
 {
  "file": "Kourovka/10_77a.lean",
  "about": "Open statements: kourovka_10_77a."
 },
 {
  "file": "OEIS/383244.lean",
  "about": "Open statements: infinitely_many_gap_product_primes.",
  "second": true
 },
 {
  "file": "Kourovka/10_60.lean",
  "about": "Open statements: kourovka_10_60, kourovka_10_60.variants.p_group."
 },
 {
  "file": "OEIS/38107.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/98.lean",
  "about": "Open statements: green_98.variants.order."
 },
 {
  "file": "OEIS/38098.lean",
  "about": "Open statements: conjecture1, conjecture2.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/97.lean",
  "about": "Open statements: green_97, green_97.variants.alpha, green_97.variants.toroidal."
 },
 {
  "file": "OEIS/37274.lean",
  "about": "Open statements: home_prime_conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/82.lean",
  "about": "Open statements: green_82."
 },
 {
  "file": "OEIS/354846.lean",
  "about": "Open statements: prime_after_deleting_reduced_residue.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/78.lean",
  "about": "Open statements: green_78.variants.strong_breuillard_green."
 },
 {
  "file": "OEIS/350877.lean",
  "about": "Open statements: every_positive_integer_occurs.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/76.lean",
  "about": "Open statements: green_76, green_76.variants.exists_constant, green_76.variants.weak_net."
 },
 {
  "file": "OEIS/34694.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/69.lean",
  "about": "Open statements: green_69, green_69.variants.elekes_szabo."
 },
 {
  "file": "OEIS/34693.lean",
  "about": "Open statements: exists_k, exists_k_stronger, a_isBigO, a_unbounded.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/58.lean",
  "about": "Open statements: green_58."
 },
 {
  "file": "OEIS/336957.lean",
  "about": "Open statements: twice_prime_inversions.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/53.lean",
  "about": "Open statements: green_53."
 },
 {
  "file": "OEIS/31157.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/52.lean",
  "about": "Open statements: green_52."
 },
 {
  "file": "OEIS/308734.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/51.lean",
  "about": "Open statements: green_51."
 },
 {
  "file": "OEIS/303656.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/4.lean",
  "about": "Open statements: green_4."
 },
 {
  "file": "OEIS/261627.lean",
  "about": "Open statements: conjecture_1, conjecture_2.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/39.lean",
  "about": "Open statements: green_39, green_39.variant_101, green_39.variant_theta."
 },
 {
  "file": "OEIS/261307.lean",
  "about": "Open statements: conjecture.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/38.lean",
  "about": "Open statements: green_38.upper."
 },
 {
  "file": "OEIS/238568.lean",
  "about": "Open statements: conjecture_1, conjecture_2, conjecture_3, conjecture_4, conjecture_5.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/37.lean",
  "about": "Open statements: green_37, green_37_asymptotic, green_37_theta, green_37_lower_bound."
 },
 {
  "file": "OEIS/2385.lean",
  "about": "Open statements: palindromic_primes_with_palindromic_prime_indices.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/32.lean",
  "about": "Open statements: green_32, green_32.variants.log_regime."
 },
 {
  "file": "OEIS/238281.lean",
  "about": "Open statements: conjecture_1, conjecture_3.",
  "second": true
 },
 {
  "file": "GreensOpenProblems/31.lean",
  "about": "Open statements: green_31.lower, green_31.variants.lower_eventually, green_31.variants.zmod_p, green_31.variants.abelian, green_31.variants.sidon_01n."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { ...A, root, slice: 'q09', files })
