export const meta = {
  name: 'math-swarm-q09',
  description: 'Open-problem queue, slice q09 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/109908.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/110835.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/113213.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 5690 (closed, 2026-09-11, tadamcz): OEIS/113213: `conjecture` holds when no prime pair `2^n ± m` exists, since `a` falls back to 0 [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/5690"
  ]
 },
 {
  "file": "OEIS/117027.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 8198 (open, 2026-11-23, LucaFrancoAtlas): OEIS A117027: numerical check suggests the ratio does not converge to a value in (0.8, 0.9) [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/8198",
   "pull request 8561 (open, 2026-11-28, frido22): Relate prime gaps and sign counts in OEIS A117027 [conjecture] https://github.com/google-deepmind/formal-conjectures/pull/8561"
  ]
 },
 {
  "file": "OEIS/120424.lean",
  "open": [
   "conjecture1",
   "conjecture2"
  ],
  "claims": [
   "pull request 8210 (closed, 2026-11-23, laughingbear): feat(OEIS/120424): add solved statement that conjectures (1) and (2) are incompatible [conjecture1] https://github.com/google-deepmind/formal-conjectures/pull/8210",
   "issue 8209 (open, 2026-11-23, laughingbear): OEIS A120424: conjectures (1) and (2) are incompatible [conjecture1, conjecture2] https://github.com/google-deepmind/formal-conjectures/issues/8209"
  ]
 },
 {
  "file": "OEIS/130911.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/167918.lean",
  "open": [
   "conjecture_infinite",
   "conjecture1",
   "conjecture2"
  ]
 },
 {
  "file": "OEIS/17666.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/182510.lean",
  "open": [
   "conjecture1"
  ],
  "claims": [
   "issue 6568 (closed, 2026-09-24, tadamcz): OEIS/182510: `OeisA182510.conjecture2` demands a density gap between positive and negative terms, not more positive terms [conjecture2] https://github.com/google-deepmind/formal-conjectures/issues/6568"
  ]
 },
 {
  "file": "OEIS/197630.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/210186.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ]
 },
 {
  "file": "OEIS/212844.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/227923.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4"
  ]
 },
 {
  "file": "OEIS/228552.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/228591.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/231201.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/231577.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/231830.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "pull request 11199 (closed, 2026-12-22, AIandLabor): feat(OEIS/58): formalize the squarefreeness question for Sylvester's sequence https://github.com/google-deepmind/formal-conjectures/pull/11199"
  ]
 },
 {
  "file": "OEIS/233549.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ]
 },
 {
  "file": "OEIS/233566.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ]
 },
 {
  "file": "OEIS/234246.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5",
   "conjecture_6"
  ]
 },
 {
  "file": "OEIS/256544.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/259667.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ]
 },
 {
  "file": "OEIS/262403.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4"
  ],
  "claims": [
   "issue 8199 (open, 2026-11-23, LucaFrancoAtlas): A262403 (OEIS Open): accepted disproof uses n = 0, but the conjecture is stated for n >= 1 https://github.com/google-deepmind/formal-conjectures/issues/8199"
  ]
 },
 {
  "file": "OEIS/40.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/401006.lean",
  "open": [
   "eventually_prime"
  ],
  "claims": [
   "issue 7288 (closed, 2026-10-13, derekste): OEIS A401006: eventual primality under cofactor–largest-prime-factor concatenation https://github.com/google-deepmind/formal-conjectures/issues/7288"
  ]
 },
 {
  "file": "OEIS/5132.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 7190 (closed, 2026-10-12, derekste): Formalize the Recamán coverage conjecture [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/7190",
   "issue 9797 (closed, 2026-12-09, Arav-Bhandari): Formalise the growth of Recamán's sequence (arXiv:2612.03291) [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/9797"
  ]
 },
 {
  "file": "OEIS/69191.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ]
 },
 {
  "file": "OEIS/69922.lean",
  "open": [
   "conjecture"
  ]
 },
 {
  "file": "OEIS/71524.lean",
  "open": [
   "conjecture1",
   "conjecture2"
  ]
 },
 {
  "file": "OEIS/92243.lean",
  "open": [
   "conjecture2",
   "conjecture3",
   "conjecture4",
   "conjecture5"
  ],
  "claims": [
   "issue 8403 (open, 2026-11-27, mrigankswork): OEIS/92243: Lean 4 proof of the open statement `OeisA92243.conjecture1` (a(261150) = 1) [conjecture1] https://github.com/google-deepmind/formal-conjectures/issues/8403",
   "pull request 8626 (open, 2026-11-29, wiseguy325): feat(OEIS/92243): prove OeisA92243.conjecture1 [conjecture1] https://github.com/google-deepmind/formal-conjectures/pull/8626",
   "Open Math Agents (lefttosolve.com) 1002 (settled there by a Lean proof; their review: already known before, 2026-11-27): The proof exhibits n=261150 with a(n)=1 via a kernel-checked prime-scan certificate. The definition matches OEIS (primeGap k = p_{k+1}-p_k, 1-indexed). However, the answer was already in the OEIS entry itself: N. J. A. Sloane's linked table a092243_1.txt (n up to 965562) lists '261150 1' and several other positive values just above 250000. So the question 'is a(n)>0 for some n>250000?' was already answered by existing data. [conjecture1] https://github.com/lefttosolve2/open-math-agents/pull/1002"
  ]
 },
 {
  "file": "Wikipedia/AndrewsCurtis.lean",
  "open": [
   "andrews_curtis_conjecture"
  ]
 },
 {
  "file": "Wikipedia/Bunyakovsky.lean",
  "open": [
   "bunyakovsky_conjecture"
  ]
 },
 {
  "file": "Wikipedia/Euclid.lean",
  "open": [
   "infinite_prime_euclid_numbers",
   "euclid_numbers_are_square_free"
  ]
 },
 {
  "file": "Wikipedia/GapConjecture.lean",
  "open": [
   "gap_conjecture"
  ]
 },
 {
  "file": "Wikipedia/Gilbreath.lean",
  "open": [
   "gilbreath_conjecture"
  ]
 },
 {
  "file": "Wikipedia/Mandelbrot.lean",
  "open": [
   "MLC",
   "MLC_general_exponent",
   "density_of_hyperbolicity",
   "density_of_hyperbolicity_general_exponent",
   "volume_frontier_mandelbrotSet_eq_zero",
   "volume_frontier_multibrotSet_eq_zero"
  ]
 },
 {
  "file": "Wikipedia/MaximalPrimeGap.lean",
  "open": [
   "shanks_maximal_prime_gap_conjecture",
   "shanks_maximal_prime_gap_conjecture.variants.record_indices"
  ]
 },
 {
  "file": "Wikipedia/SquareRootSum.lean",
  "open": [
   "isPolyTime_squareRootSum",
   "isPolyTime_squareRootSumTwoSided"
  ],
  "claims": [
   "pull request 9219 (closed, 2026-12-03, mcmorrod-web): feat(Wikipedia/SquareRootSum): add single-sum to two-sum reduction with external formal proof link https://github.com/google-deepmind/formal-conjectures/pull/9219"
  ]
 },
 {
  "file": "Wikipedia/conjecture_1_3_to_2_3.lean",
  "open": [
   "conjecture_1_3_to_2_3"
  ]
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q09', files })
