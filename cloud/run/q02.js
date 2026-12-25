export const meta = {
  name: 'math-swarm-q02',
  description: 'Open-problem queue, slice q02 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "GreensOpenProblems/100.lean",
  "open": [
   "green_100.variants.higman_isSofic",
   "green_100.variants.higman_isHyperlinear"
  ],
  "claims": [
   "pull request 10212 (open, 2026-12-11, pietrobogani): feat(Randomstrasse): add the Matrix Spencer conjecture (Problem 1) https://github.com/google-deepmind/formal-conjectures/pull/10212"
  ]
 },
 {
  "file": "GreensOpenProblems/13.lean",
  "open": [
   "green_13",
   "green_13.variants.some_exponent",
   "green_13.variants.symmetricColouringConjecture"
  ]
 },
 {
  "file": "GreensOpenProblems/58.lean",
  "open": [
   "green_58"
  ]
 },
 {
  "file": "GreensOpenProblems/69.lean",
  "open": [
   "green_69.variants.elekes_szabo"
  ],
  "claims": [
   "pull request 11122 (open, 2026-12-22, barislabs): chore(GreensOpenProblems/69): link the Palomar entry for `green_69` [green_69] https://github.com/google-deepmind/formal-conjectures/pull/11122"
  ]
 },
 {
  "file": "GreensOpenProblems/73.lean",
  "open": [
   "green_73"
  ]
 },
 {
  "file": "GreensOpenProblems/78.lean",
  "open": [
   "green_78.variants.strong_breuillard_green"
  ],
  "claims": [
   "issue 1733 (closed, 2026-01-18, rao107): Green's Open Problems #78 https://github.com/google-deepmind/formal-conjectures/issues/1733"
  ]
 },
 {
  "file": "GreensOpenProblems/82.lean",
  "open": [
   "green_82"
  ],
  "claims": [
   "pull request 5067 (closed, 2026-08-20, alexgrebeshok-coder): feat: formalize Green's Open Problem 82 https://github.com/google-deepmind/formal-conjectures/pull/5067"
  ]
 },
 {
  "file": "GreensOpenProblems/97.lean",
  "open": [
   "green_97",
   "green_97.variants.alpha",
   "green_97.variants.toroidal"
  ]
 },
 {
  "file": "GreensOpenProblems/98.lean",
  "open": [
   "green_98.variants.order"
  ]
 },
 {
  "file": "Kourovka/10_60.lean",
  "open": [
   "kourovka_10_60",
   "kourovka_10_60.variants.p_group"
  ]
 },
 {
  "file": "Kourovka/11_17b.lean",
  "open": [
   "kourovka_11_17b"
  ]
 },
 {
  "file": "Kourovka/11_48.lean",
  "open": [
   "kourovka_11_48"
  ]
 },
 {
  "file": "Kourovka/11_56a.lean",
  "open": [
   "kourovka_11_56a"
  ]
 },
 {
  "file": "Kourovka/16_4.lean",
  "open": [
   "kourovka_16_4"
  ]
 },
 {
  "file": "Kourovka/17_118.lean",
  "open": [
   "kourovka_17_118"
  ]
 },
 {
  "file": "Kourovka/17_41.lean",
  "open": [
   "kourovka_17_41a",
   "kourovka_17_41b"
  ]
 },
 {
  "file": "Kourovka/17_69.lean",
  "open": [
   "kourovka_17_69"
  ]
 },
 {
  "file": "Kourovka/18_4a.lean",
  "open": [
   "kourovka_18_4a"
  ]
 },
 {
  "file": "Kourovka/19_11.lean",
  "open": [
   "kourovka_19_11"
  ]
 },
 {
  "file": "Kourovka/19_12.lean",
  "open": [
   "kourovka_19_12"
  ]
 },
 {
  "file": "Kourovka/19_78.lean",
  "open": [
   "kourovka_19_78"
  ]
 },
 {
  "file": "Kourovka/1_20.lean",
  "open": [
   "kourovka_1_20",
   "kourovka_1_20.variants.classes"
  ],
  "claims": [
   "issue 1910 (closed, 2026-01-28, rwst): Kourovka 1.20 https://github.com/google-deepmind/formal-conjectures/issues/1910"
  ]
 },
 {
  "file": "Kourovka/1_40.lean",
  "open": [
   "kourovka_1_40"
  ],
  "claims": [
   "issue 1915 (closed, 2026-01-28, rwst): Kourovka 1.40 https://github.com/google-deepmind/formal-conjectures/issues/1915"
  ]
 },
 {
  "file": "Kourovka/20_115.lean",
  "open": [
   "kourovka_20_115"
  ]
 },
 {
  "file": "Kourovka/20_37.lean",
  "open": [
   "kourovka_20_37"
  ]
 },
 {
  "file": "ErdosProblems/1157.lean",
  "open": [
   "erdos_1157",
   "erdos_1157.variants.brown_erdos_sos"
  ],
  "claims": [
   "issue 1989 (closed, 2026-02-01, franzhusch): Erdős Problem 1157: Turán Numbers for Hypergraph Families https://github.com/google-deepmind/formal-conjectures/issues/1989",
   "Open Math Agents (lefttosolve.com) 185601 (Lean proof there uses a flaw or a placeholder answer of the formal statement; the real question is not settled by it, 2026-12-12): The formal-conjectures statement is a value question with a `sorry` placeholder answer; the proof only supplies `OMA.answer` and proves the statement with it. OMA.answer = Nat.log of a radix digit of a product encoding over all r-sets and k-sets (the docstring says 'the integers involved are large'): the extremal number by encoding. Per the review rules an answer that re-encodes the asked quantity solves nothing. [erdos_1157] https://github.com/lefttosolve2/open-math-agents/pull/185601"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/15.lean",
  "open": [
   "erdos_15.variants.prime_gaps",
   "erdos_15.variants.weighted_prime_gaps"
  ],
  "claims": [
   "issue 4979 (closed, 2026-08-15, Kuberwastaken): Erdős 15: `Summable` encodes absolute convergence, so the RHS is provably false; the question is about conditional convergence [erdos_15] https://github.com/google-deepmind/formal-conjectures/issues/4979",
   "issue 195 (closed, 2025-06-10, mo271): Erdős Problem 15: Convergence of a sum involving prime reciprocals https://github.com/google-deepmind/formal-conjectures/issues/195",
   "pull request 10930 (open, 2026-12-20, ahaytoumi97): feat(ErdosProblems/15): add Tao's reductions to the parity of π(m), with their Palomar proof [erdos_15] https://github.com/google-deepmind/formal-conjectures/pull/10930"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/1220.lean",
  "open": [
   "erdos_1220"
  ]
 },
 {
  "file": "ErdosProblems/301.lean",
  "open": [
   "erdos_301.parts.i.liminf",
   "erdos_301.parts.i.limsup",
   "erdos_301.parts.ii"
  ],
  "claims": [
   "issue 477 (closed, 2025-07-29, mo271): Erdős Problem 301 https://github.com/google-deepmind/formal-conjectures/issues/477",
   "issue 11078 (open, 2026-12-21, TWildberger): Erdős Problem 301: Lean 4.36.0 formalization of lower/upper density bounds and sharpened 17/20 variant [erdos_301.parts.ii] https://github.com/google-deepmind/formal-conjectures/issues/11078"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/451.lean",
  "open": [
   "erdos_451.upper_bound"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/472.lean",
  "open": [
   "erdos_472",
   "erdos_472.variants.inclusive_history",
   "erdos_472.variants.seed_three_five"
  ],
  "second": true
 },
 {
  "file": "OEIS/134876.lean",
  "open": [
   "proth_prime_count_asymptotic"
  ],
  "second": true
 },
 {
  "file": "OEIS/166.lean",
  "open": [
   "perfect_power"
  ],
  "claims": [
   "pull request 11221 (closed, 2026-12-22, AIandLabor): feat(Wikipedia/SubfactorialPrime): formalize the question of infinitely many subfactorial primes https://github.com/google-deepmind/formal-conjectures/pull/11221"
  ],
  "second": true
 },
 {
  "file": "OEIS/224748.lean",
  "open": [
   "kamenetsky_conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/2385.lean",
  "open": [
   "palindromic_primes_with_palindromic_prime_indices"
  ],
  "claims": [
   "issue 7191 (closed, 2026-10-12, derekste): Formalize infinitude of decimal palindromic primes https://github.com/google-deepmind/formal-conjectures/issues/7191"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/580.lean",
  "open": [
   "erdos_580",
   "erdos_580.variants.komlos_sos"
  ],
  "claims": [
   "pull request 8360 (closed, 2026-11-27, timlantin): feat(ErdosProblems/580): Erdős–Füredi–Loebl–Sós n/2–n/2–n/2 conjecture [erdos_580] https://github.com/google-deepmind/formal-conjectures/pull/8360",
   "pull request 11367 (open, 2026-12-22, AIandLabor): Formalize the Loebl–Komlós–Sós Conjecture https://github.com/google-deepmind/formal-conjectures/pull/11367"
  ]
 },
 {
  "file": "ErdosProblems/676.lean",
  "open": [
   "erdos_676.variants.selfridge_wagstaff"
  ],
  "claims": [
   "pull request 9150 (open, 2026-12-02, miraleung): feat(ErdosProblems/676): link disproof of Erdos676.erdos_676 [erdos_676] https://github.com/google-deepmind/formal-conjectures/pull/9150",
   "Open Math Agents (lefttosolve.com) 4600 (settled there by a Lean proof; their review: already known before, 2026-11-27): The statement (n = a p^2 + b, p prime, a>=1, 0<=b<p, eventually) faithfully renders #676, and the disproof (a dyadic sieve plus moment estimates giving >> X/log X exceptions in (X,2X]) is a real argument. The file is explicitly a port of the earlier disproof by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer (github.com/Ghuffy1/erdos676, Lean endpoint Erdos676.erdos676_negative; their review is still pending). The result therefore predates this PR. It is not yet recorded on erdosproblems.com, which still lists the problem as open. [erdos_676] https://github.com/lefttosolve2/open-math-agents/pull/4600"
  ]
 },
 {
  "file": "ErdosProblems/778.lean",
  "open": [
   "erdos_778.parts.i",
   "erdos_778.parts.ii",
   "erdos_778.parts.iii"
  ],
  "claims": [
   "issue 940 (closed, 2025-10-11, mo271): Erdős Problem 778 https://github.com/google-deepmind/formal-conjectures/issues/940",
   "issue 10670 (closed, 2026-12-16, TWildberger): Add Lean 4 formal_proof link for FormalConjectures/ErdosProblems/778.lean (star_succ & star_density) https://github.com/google-deepmind/formal-conjectures/issues/10670"
  ]
 },
 {
  "file": "OEIS/354846.lean",
  "open": [
   "prime_after_deleting_reduced_residue"
  ],
  "second": true
 },
 {
  "file": "OEIS/397619.lean",
  "open": [
   "prime_adjacent_products_add_one"
  ],
  "second": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q02', files })
