export const meta = {
  name: 'math-swarm-q08',
  description: 'Open-problem queue, slice q08 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/542.lean",
  "open": [
   "erdos_542.variants.only_two"
  ],
  "claims": [
   "pull request 8986 (open, 2026-12-01, shubhamphal): feat(ErdosProblems/542): mark erdos_542.variants.one_add_little_o solved [erdos_542.variants.one_add_little_o] https://github.com/google-deepmind/formal-conjectures/pull/8986",
   "issue 6315 (closed, 2026-09-19, Konamiu): Erdős Problem 542 https://github.com/google-deepmind/formal-conjectures/issues/6315",
   "issue 6468 (closed, 2026-09-22, tadamcz): ErdosProblems/542: Coverage statements admit `A = {1}`, and `log_power`'s exponent `c` elaborates as ℕ https://github.com/google-deepmind/formal-conjectures/issues/6468"
  ]
 },
 {
  "file": "Wikipedia/SmithNumber.lean",
  "open": [
   "infinite_smith_brothers"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/SolitaryNumber.lean",
  "open": [
   "is_ten_solitary",
   "infinite_club_exists"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Taxicab.lean",
  "open": [
   "taxicab_for_5_2_2",
   "taxicab_for_5_2_n"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ThabitNumber.lean",
  "open": [
   "infinitely_many_thabit_primes",
   "exists_thabit_amicable_exponent_gt_seven"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/555.lean",
  "open": [
   "erdos_555"
  ]
 },
 {
  "file": "Wikipedia/UntouchableNumber.lean",
  "open": [
   "unique_odd_untouchable_conjecture"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/WieferichMirimanoffPrime.lean",
  "open": [
   "exists_isWieferichPrime_and_isMirimanoffPrime",
   "isMirimanoffPrime_iff"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/WieferichPrime.lean",
  "open": [
   "infinite_isWieferichPrime",
   "isWieferichPrime_iff",
   "infinite_isWieferichPrimeBase",
   "exists_isWieferichPrimeBase_47"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/WoodalPrimes.lean",
  "open": [
   "infinitely_many_woodall_primes"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/572.lean",
  "open": [
   "erdos_572"
  ]
 },
 {
  "file": "ErdosProblems/579.lean",
  "open": [
   "erdos_579"
  ]
 },
 {
  "file": "ErdosProblems/583.lean",
  "open": [
   "erdos_583"
  ]
 },
 {
  "file": "ErdosProblems/609.lean",
  "open": [
   "erdos_609"
  ],
  "claims": [
   "pull request 8839 (open, 2026-11-30, jonradoff): feat(ErdosProblems/609): add f(3) = 5 and f(4) = 7 as variants https://github.com/google-deepmind/formal-conjectures/pull/8839"
  ]
 },
 {
  "file": "ErdosProblems/614.lean",
  "open": [
   "erdos_614"
  ],
  "claims": [
   "Open Math Agents (lefttosolve.com) (Lean proof there uses a flaw or a placeholder answer of the formal statement; the real question is not settled by it, 2026-12-12): Verification sweep of 12 Dec 2026: the statement asks to determine a value (the answer `erdos_614.answer`), but its answer slot is an opaque `sorry` with no placeholder entry in data/placeholders.json, so the skeleton asks to prove exactly that target: it can be neither proved nor refuted as stated. Unflag once the answer slot is fillable (a data/placeholders.json entry) or the statement is restated. [erdos_614] https://github.com/lefttosolve2/open-math-agents/tree/main/data/settled_elsewhere"
  ]
 },
 {
  "file": "ErdosProblems/616.lean",
  "open": [
   "erdos_616"
  ],
  "claims": [
   "pull request 11721 (open, 2026-12-24, ramuza0113-sketch): feat(ErdosProblems/616): add EHT91 bounds, monotonicity, and local transversal API [erdos_616] https://github.com/google-deepmind/formal-conjectures/pull/11721",
   "issue 11720 (open, 2026-12-24, ramuza0113-sketch): Erdős Problem 616: [EHT91] bounds, monotonicity, and local transversal API [erdos_616] https://github.com/google-deepmind/formal-conjectures/issues/11720"
  ]
 },
 {
  "file": "ErdosProblems/683.lean",
  "open": [
   "erdos_683",
   "erdos_683.variant.exp_sqrt"
  ]
 },
 {
  "file": "ErdosProblems/685.lean",
  "open": [
   "erdos_685.parts.i",
   "erdos_685.parts.ii"
  ]
 },
 {
  "file": "ErdosProblems/691.lean",
  "open": [
   "erdos_691"
  ],
  "claims": [
   "Open Math Agents (lefttosolve.com) 7394 (Lean proof there uses a flaw or a placeholder answer of the formal statement; the real question is not settled by it, 2026-11-27): Erdos asks for 'a necessary and sufficient condition' on A for M_A to have density 1, which is an open-ended request. The formal statement erdos_691.answer = (fun A => (multiples A).HasDensity 1) is satisfied by the tautological answer. So it accepts any equivalent predicate and cannot tell a real answer from a restatement. The submitted OMA.answer says that A meets every 'AdmissibleTest'. A test is an arbitrary infinite sequence of finite divisor-closed sets on prime blocks satisfying a harmonic-mass retention inequality, so the criterion quantifies over an uncountable family of obstruction certificates. It is a dual reformulation of the Behrend property, not an arithmetic condition on A. T [erdos_691] https://github.com/lefttosolve2/open-math-agents/pull/7394"
  ]
 },
 {
  "file": "ErdosProblems/711.lean",
  "open": [
   "erdos_711.parts.i"
  ],
  "claims": [
   "issue 911 (closed, 2025-10-09, mo271): Erdős Problem 711 https://github.com/google-deepmind/formal-conjectures/issues/911"
  ]
 },
 {
  "file": "ErdosProblems/713.lean",
  "open": [
   "erdos_713.parts.ii"
  ],
  "claims": [
   "Open Math Agents (lefttosolve.com) (Lean proof merged there, not reviewed): a Lean proof (or disproof) of this statement is merged there; it has no review verdict yet [erdos_713.parts.i] https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos713.erdos_713.parts.i.lean"
  ]
 },
 {
  "file": "ErdosProblems/714.lean",
  "open": [
   "erdos_714"
  ]
 },
 {
  "file": "ErdosProblems/761.lean",
  "open": [
   "erdos_761.parts.i",
   "erdos_761.parts.ii"
  ]
 },
 {
  "file": "ErdosProblems/766.lean",
  "open": [
   "erdos_766.parts.i",
   "erdos_766.variants.minExtremalNumber_estimate"
  ],
  "claims": [
   "issue 8201 (open, 2026-11-23, mnn31): Erdős 766: parts.ii (f₁ strict monotonicity) has a short proof as formalized [erdos_766.parts.ii] https://github.com/google-deepmind/formal-conjectures/issues/8201",
   "pull request 8484 (open, 2026-11-27, timlantin): feat(ErdosProblems/766): link a formal proof of erdos_766.parts.ii [erdos_766.parts.ii, erdos_766.variants.minExtremalNumber_strictMonoOn] https://github.com/google-deepmind/formal-conjectures/pull/8484",
   "Open Math Agents (lefttosolve.com) 9389 (Lean proof there uses a flaw or a placeholder answer of the formal statement; the real question is not settled by it, 2026-11-27): erdosproblems.com/766 asks whether f(n;k,l) = min ex(n;G) (G over graphs with k vertices and l edges) is strictly monotone in l for fixed k and large n. Upstream formalized part ii instead for Erdős's 1964 f_1 (forcingNumber: every graph with m edges contains SOME k-vertex graph with l edges). [Er64c] does say 'we write f for f_1'. But under f_1 the claim is a five-line triviality: add a missing edge, take the forced (k,l+1)-subgraph, and drop the added edge. Erdős, who wrote that he could not prove it, evidently did not mean that. The PR itself concedes: 'Read literally it is easy ... It does not address the version on erdosproblems.com ... The formal statement of part ii may be worth revis [erdos_766.parts.ii] https://github.com/lefttosolve2/open-math-agents/pull/9389"
  ]
 },
 {
  "file": "ErdosProblems/77.lean",
  "open": [
   "erdos_77"
  ]
 },
 {
  "file": "ErdosProblems/790.lean",
  "open": [
   "erdos_790.parts.i"
  ],
  "claims": [
   "pull request 9146 (open, 2026-12-02, miraleung): feat(ErdosProblems/790): link proofs for erdos_790.parts.iii and near_linear [erdos_790.parts.iii, erdos_790.variants.near_linear] https://github.com/google-deepmind/formal-conjectures/pull/9146",
   "issue 947 (open, 2025-10-11, mo271): Erdős Problem 790 https://github.com/google-deepmind/formal-conjectures/issues/947",
   "Open Math Agents (lefttosolve.com) 4142 (settled there by a Lean proof; their review: already known before, 2026-11-27): The statement and the definition of l(n) are faithful. The disproof proves l(n) >= n/(1024 (log n)^2), so l(n) = n^{1-o(1)} and no c>0 works. It is a port of hongjin-he/erdos-lean, which formalizes Samuel Korsky, 'Large Sum-Free Subsets of Sets of Integers' (preprint, September 2026). That proof was posted as a proof claim on the erdosproblems forum on 2026-09-13, so the result predates the submission. [erdos_790.parts.iii] https://github.com/lefttosolve2/open-math-agents/pull/4142",
   "Open Math Agents (lefttosolve.com) 4146 (settled there by a Lean proof; their review: already known before, 2026-11-27): The statement l(n) >= n^(1-eps) eventually is faithful to the CKS75 suggestion, and the sum-free definition with distinct elements matches. The proof ports hongjin-he/erdos-lean's formalization of Samuel Korsky's 2026 preprint 'Large Sum-Free Subsets of Sets of Integers' (l(n) >= n/(1024 log^2 n)). That result is recorded as a proof claim (Korsky, using GPT Astra) on erdosproblems.com/790. [erdos_790.variants.near_linear] https://github.com/lefttosolve2/open-math-agents/pull/4146"
  ]
 },
 {
  "file": "ErdosProblems/792.lean",
  "open": [
   "erdos_792"
  ],
  "claims": [
   "issue 949 (closed, 2025-10-11, mo271): Erdős Problem 792 https://github.com/google-deepmind/formal-conjectures/issues/949",
   "pull request 7612 (closed, 2026-10-25, AItoBit): Add verified classical bounds for Erdős 792 https://github.com/google-deepmind/formal-conjectures/pull/7612"
  ]
 },
 {
  "file": "ErdosProblems/805.lean",
  "open": [
   "erdos_805.parts.ii"
  ],
  "claims": [
   "Open Math Agents (lefttosolve.com) (Lean proof merged there, not reviewed): a Lean proof (or disproof) of this statement is merged there; it has no review verdict yet [erdos_805.parts.i] https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos805.erdos_805.parts.i.lean"
  ]
 },
 {
  "file": "ErdosProblems/831.lean",
  "open": [
   "erdos_831"
  ]
 },
 {
  "file": "ErdosProblems/838.lean",
  "open": [
   "erdos_838.parts.i",
   "erdos_838.parts.ii"
  ],
  "claims": [
   "pull request 5984 (closed, 2026-09-13, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 838 https://github.com/google-deepmind/formal-conjectures/pull/5984"
  ]
 },
 {
  "file": "ErdosProblems/839.lean",
  "open": [
   "erdos_839.parts.i",
   "erdos_839.parts.ii"
  ]
 },
 {
  "file": "ErdosProblems/864.lean",
  "open": [
   "erdos_864"
  ],
  "claims": [
   "issue 988 (closed, 2025-10-11, mo271): Erdős Problem 864 https://github.com/google-deepmind/formal-conjectures/issues/988",
   "pull request 7704 (open, 2026-10-30, Nas01010101): fix(ErdosProblems/328): state the negative answer for every `C` https://github.com/google-deepmind/formal-conjectures/pull/7704"
  ]
 },
 {
  "file": "ErdosProblems/87.lean",
  "open": [
   "erdos_87.parts.i",
   "erdos_87.parts.ii"
  ]
 },
 {
  "file": "ErdosProblems/876.lean",
  "open": [
   "erdos_876.parts.ii"
  ],
  "claims": [
   "issue 996 (closed, 2025-10-12, mo271): Erdős Problem 876 https://github.com/google-deepmind/formal-conjectures/issues/996",
   "pull request 5860 (closed, 2026-09-12, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 876 [erdos_876.parts.ii] https://github.com/google-deepmind/formal-conjectures/pull/5860",
   "pull request 9541 (open, 2026-12-07, synsis): feat(ErdosProblems/876): add Lean 4 formal proof for `erdos_876.variants.density_zero` https://github.com/google-deepmind/formal-conjectures/pull/9541"
  ]
 },
 {
  "file": "ErdosProblems/901.lean",
  "open": [
   "erdos_901"
  ],
  "claims": [
   "pull request 11757 (open, 2026-12-24, matheusmonteiro15): feat(Wikipedia/PropertyB): add classical solved bounds on m(n) and link Palomar proof https://github.com/google-deepmind/formal-conjectures/pull/11757"
  ]
 },
 {
  "file": "ErdosProblems/917.lean",
  "open": [
   "erdos_917.parts.ii"
  ],
  "claims": [
   "pull request 9148 (open, 2026-12-02, miraleung): feat(ErdosProblems/917): link disproof of erdos_917.variants.three_dvd [erdos_917.variants.three_dvd] https://github.com/google-deepmind/formal-conjectures/pull/9148",
   "Open Math Agents (lefttosolve.com) (settled there by a Lean proof; their review: already known before, 2026-11-30): Night review: Faithful (refutes the universal claim f_k(n) ~ (1/2)(1-1/(k/3))n^2 for all k>=6 with 3|k, using k=18), but the header credits Qiyuan Gu's erdosproblems proof claim of 5 Sep 2026 and Zenodo note 10.5281/zenodo.22569201, which already refutes it for every k>=12 with 3|k via Pegden's module; 1200 lines, no sorry/axiom/native_decide. [erdos_917.variants.three_dvd] https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos917.erdos_917.variants.three_dvd.lean"
  ]
 },
 {
  "file": "ErdosProblems/933.lean",
  "open": [
   "erdos_933"
  ]
 },
 {
  "file": "ErdosProblems/977.lean",
  "open": [
   "erdos_977.variants.factorial"
  ],
  "claims": [
   "pull request 5914 (closed, 2026-09-12, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 977 [erdos_977.variants.factorial] https://github.com/google-deepmind/formal-conjectures/pull/5914",
   "issue 6254 (closed, 2026-09-18, Konamiu): Erdős Problem 977 https://github.com/google-deepmind/formal-conjectures/issues/6254"
  ]
 },
 {
  "file": "Millennium/BSD.lean",
  "open": [
   "strongBSD",
   "strongBSD"
  ],
  "claims": [
   "issue 10277 (open, 2026-12-12, tristan-mrtn): Proposal: solved variant of weak BSD for the curves y² = x³ − p²x, p ≡ 3 (mod 8) [weakBSD, weakBSD] https://github.com/google-deepmind/formal-conjectures/issues/10277",
   "issue 8549 (open, 2026-11-28, dumdave-tech): Statements whose type depends on sorryAx through a definition (audit of main) [weakBSD, strongBSD, weakBSD, strongBSD] https://github.com/google-deepmind/formal-conjectures/issues/8549",
   "pull request 9714 (open, 2026-12-08, StevenHrovat): feat(Millennium/BSD): add the original BSD partial Euler product asymptotic and Goldfeld's theorem https://github.com/google-deepmind/formal-conjectures/pull/9714",
   "issue 9713 (open, 2026-12-08, StevenHrovat): BSD: add the original 1965 partial-Euler-product asymptotic and Goldfeld's theorem https://github.com/google-deepmind/formal-conjectures/issues/9713",
   "issue 11108 (open, 2026-12-22, DSHCorrectover): Status update: WeierstrassCurve.Affine.Rat.weakBSD (weak BSD over Q) proven in openai/math@25d68c07 — independent audit attached [weakBSD, weakBSD] https://github.com/google-deepmind/formal-conjectures/issues/11108"
  ]
 },
 {
  "file": "OEIS/101779.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "pull request 10997 (open, 2026-12-21, AItoBit): test(OEIS): relate A101779 to prime tuples and A103151 to weak Goldbach https://github.com/google-deepmind/formal-conjectures/pull/10997"
  ]
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q08', files })
