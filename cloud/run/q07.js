export const meta = {
  name: 'math-swarm-q07',
  description: 'Open-problem queue, slice q07 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/1117.lean",
  "open": [
   "erdos_1117.part.b"
  ],
  "claims": [
   "issue 1967 (closed, 2026-02-01, franzhusch): Erdős Problem 1117: Maximum Modulus Points Distribution https://github.com/google-deepmind/formal-conjectures/issues/1967",
   "pull request 8187 (open, 2026-11-22, maugomez77): feat(ErdosProblems): add Erdős Problem 1117 https://github.com/google-deepmind/formal-conjectures/pull/8187"
  ],
  "earlier": "solved_in_literature, tractability 8: erdos_1117.part.b (∃ entire non-monomial f with ν(r) → ∞) is FALSE. Yunpeng Li (arXiv:2610.15067, Oct 2026) proves that for f = z^m g with g(0) ≠ 0 and first Taylor gap k, {r : ν_f(r) > 2k} is locally finite. So liminf ν_f ≤ 2k < ∞ for every nonzero non-monomial entire f. Li also has a Lean 4 development with standard axioms only: MaximumModulus.bounded_maxPoints_at_arbitrarily_large_radii (∃ B, ∀ R > 0, ∃ r > R, the max set is finite with ncard ≤ B). I did not compile it. I independently reconstructed and checked a proof that ν ≤ 2k off a countable set of radii, which already refutes the Lean statement. The ingredients are: maximum points give pairs (z, z̄) in one fiber of Φ(z,w) = (zw, A(z)) on Y = {A(z) = B(w)}, with A = m + zg'/g; a univalent k-th-root coordinate gives at most 2k pairs for |s| < ε²; s is nonconstant on Y via J_s = g(z)g♯(s/z); Φ is proper off p = m; and an open-closed s-projection argument. I also checked the formal bridge: for r > 0 the sSup set equals Li's set. No conflict with Glücksam–Pardo-Simón, who count only ε-approximate maxima. Next step suggested: Compile Li's Lean development and the bridging draft, then retag part.b as research solved with answer 'no' (state as ¬∃ …)."
 },
 {
  "file": "OEIS/87571.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/93818.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/945.lean",
  "open": [
   "every_prime_occurs"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/1131.lean",
  "open": [
   "erdos_1131.parts.i"
  ],
  "claims": [
   "issue 1970 (closed, 2026-02-01, franzhusch): Erdős Problem 1131: Lebesgue Function Integral Minimization https://github.com/google-deepmind/formal-conjectures/issues/1970"
  ],
  "earlier": "no_progress, tractability 0: The only open statement is erdos_1131.parts.i: M n = answer n, the exact minimum over n nodes in [−1,1] of ∫ Σ l_k². This is a value question with no known closed form; Fejér, Szabados and ESVV94 give bounds only, and part ii was disproved in 2026. Formalization checked: M 0 = 0 and M 1 = 2, and the value set is nonempty and bounded below, so the sInf is meaningful. No flaw found. Next step suggested: None."
 },
 {
  "file": "Wikipedia/Agrawal.lean",
  "open": [
   "agrawal_conjecture",
   "agrawal_conjecture.variants.popovych"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/AlmostPerfectNumbers.lean",
  "open": [
   "exists_almost_perfect_not_power_of_two"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/BalancedPrimes.lean",
  "open": [
   "balanced_primes",
   "balanced_primes_order"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/BetrothedNumbers.lean",
  "open": [
   "same_parity_betrothed",
   "infinitely_many_betrothed"
  ],
  "claims": [
   "issue 4998 (closed, 2026-08-15, Kuberwastaken): Wikipedia/BetrothedNumbers: `same_parity_betrothed` omits `m ≠ n`, so it is satisfied by a quasiperfect number [same_parity_betrothed] https://github.com/google-deepmind/formal-conjectures/issues/4998"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Buchi.lean",
  "open": [
   "buchi_problem",
   "buchi_problem_M5"
  ],
  "claims": [
   "issue 5602 (open, 2026-09-11, j2d9w5xtjn-png): Claimed resolutions with unsettled evidence: Büchi, Dean (k=5), Pierce–Birkhoff [buchi_problem, buchi_problem_M5] https://github.com/google-deepmind/formal-conjectures/issues/5602"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/1143.lean",
  "open": [
   "erdos_1143"
  ],
  "claims": [
   "issue 1976 (open, 2026-02-01, franzhusch): Erdős Problem 1143 https://github.com/google-deepmind/formal-conjectures/issues/1976",
   "pull request 6007 (closed, 2026-09-14, raopratik): feat(ErdosProblems): formalise Erdős Problem 1143 (multiples in short intervals) [erdos_1143] https://github.com/google-deepmind/formal-conjectures/pull/6007"
  ],
  "earlier": "no_progress, tractability 1: The definitions check out. multiples counts x in (a, a+k] divisible by some p in P, and F is a min over a. extremal is a min over u-element prime sets of F at length floor(alpha max P), and is 0 at u = 0. The theorem is a value question with answer := sorry, so it is resolved only by the exact Theta-order for every real alpha >= 3. Known bounds: 2 sqrt(u) <= extremal (variants.lower, since floor(alpha M) >= 3M >= 2M). F is monotone in k, so Ruzsa's bound gives extremal(alpha, u) = O((u log u)^{1 - 1/ceil(alpha)}). The gap is unresolved: the cited Plasma AI wiki says it 'says nothing sharp for alpha >= 3'. Palomar entry PALOMAR-2026-12-25-000002 formalizes only variants.short and variants.ruzsa, not the open statement. Next step suggested: Possible line of attack, unchecked: when k >= 3 max P, each prime gives a 3-AP with difference p in the set of multiples. Lower bounds therefore reduce to the minimum size N of a set containing u 3-APs with distinct differences. A Balog-Szemerédi-Gowers argument should give u <= N^{2-c}, hence extremal >= u^{1/2+c'}. That would be a partial improvement only."
 },
 {
  "file": "ErdosProblems/1172.lean",
  "open": [
   "erdos_1172.part1",
   "erdos_1172.part2",
   "erdos_1172.part3"
  ],
  "earlier": "misformalized, tractability 2: erdos_1172.part1 (GCH → OrdinalRamsey (ω_3) (ω_2) (ω_1+2)) is tagged research open but is provable. GCH at o = 1 gives 2^ℵ₁ = ℵ₂, so ω₃ = (2^ℵ₁)⁺. The Erdős–Rado theorem (2^κ)⁺ → (κ⁺)²_κ with κ = ℵ₁ then gives, for any red/blue colouring, a homogeneous H of cardinality ℵ₂. Its order type is ≥ ω₂ > ω₁+2. Its initial segment of type ω₂ is a red clique if H is red; its initial segment of type ω₁+2 is a blue clique if H is blue. Alternatively, Erdős–Rado at κ = ℵ₁ gives OrdinalRamsey ω₃ (ω₂+1) (ω₂+1), the next case of the file's own erdos_rado_binary_instance, and Part 1 follows by monotonicity in the targets. Baumgartner–Hajnal–Todorcevic 1993 Thm 3.1 is stronger still. erdosproblems.com/1172 states the same relation and cites Erdős–Rado, so the source itself is trivial as written and probably has a typo. BHT's list of the simplest open GCH problems contains Parts 2 and 3 verbatim plus ω₃ → (ω₂+2)²_ω, which is the likely intended Part 1 (an inference). Parts 2 and 3 are formalized faithfully and remain open; no progress on them. No Lean proof was compiled, because Erdős–Rado is not in Mathlib. Next step suggested: Re-tag part1 as solved, or replace it with the intended relation (probably ω₃ → (ω₂+2)²_ω) after checking the original Erdős–Hajnal source. Report the typo to erdosproblems.com. Formalizing Erdős–Rado would close part1 in Lean."
 },
 {
  "file": "ErdosProblems/1181.lean",
  "open": [
   "erdos_1181"
  ],
  "earlier": "no_progress, tractability 1: The formal statement matches the source, and it is identical to Erdos457 one_sub: q(n,x) is the least prime not dividing ∏_{i≤⌊x⌋}(n+i), and the bound is in natural log. The trivial bound q ≤ (1+o(1))(log n)² comes from θ(q) ≤ log ∏(n+i). It coincides with the barrier of Gallagher's larger sieve: with ν(p) = k residues for k < p < x, the denominator θ(x)/k − log N is positive only for x > k². Gaining a constant factor needs new arithmetic input. Heuristics (Tao) suggest a much smaller truth. Open; no progress. Next step suggested: None realistic in a day."
 },
 {
  "file": "ErdosProblems/1208.lean",
  "open": [
   "erdos_1208"
  ],
  "earlier": "no_progress, tractability 0: This is a value question: the formal statement asks for F_d(n) =Θ answer d, with the answer left as sorry. The definitions (PairwiseDistinctDistances, sSup/sInf over nonempty bounded sets of naturals) are sound. The true order of F_d(n) is unknown. In the plane, Clemen–Führer–Roche-Newton give n^{1/3} ≪ F_2(n) and Lee–Pohoata–Zhu give F_2(n) ≪ n^{1/2-δ}. In general dimension, n^{1/(3d-3)} ≪ F_d(n) ≪ n^{1/d}. No resolution found. Next step suggested: None; it requires determining the growth exponent."
 },
 {
  "file": "Wikipedia/DedekindNumber.lean",
  "open": [
   "M_eq",
   "Dedekind_10"
  ],
  "claims": [
   "issue 2360 (closed, 2026-02-19, franzhusch): Dedekind Numbers for n ≥ 10 https://github.com/google-deepmind/formal-conjectures/issues/2360",
   "issue 3490 (closed, 2026-03-09, franzhusch): Dedekind Numbers Closed Form https://github.com/google-deepmind/formal-conjectures/issues/3490",
   "issue 3596 (open, 2026-03-17, mo271): Missing docstrings https://github.com/google-deepmind/formal-conjectures/issues/3596"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/DescartesNumber.lean",
  "open": [
   "descartes_number_unique"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Emirp.lean",
  "open": [
   "infinitude_question"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ErdosMoser.lean",
  "open": [
   "erdos_moser_conjecture"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/322.lean",
  "open": [
   "erdos_322",
   "erdos_322.variants.hypothesis_K_star"
  ],
  "earlier": "no_progress, tractability 0: Both statements are faithful. representationCount counts ordered positive k-tuples, with bases bounded by n, which is enough. The main statement needs r_k(n) > n^c infinitely often for every k >= 3. Mahler (1936) settles k = 3 (>> n^{1/12}); k >= 4 is open, since no polynomial identities or norm-form structure are known that would give polynomially many representations. Hardy-Littlewood Hypothesis K* is a famous open problem. No progress."
 },
 {
  "file": "Wikipedia/FeitThompsonPrimeConjecture.lean",
  "open": [
   "feit_thompson_primes"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Fermat.lean",
  "open": [
   "fermat_number_are_composite",
   "infinite_fermat_primes",
   "infinite_fermat_composite",
   "exists_fermat_not_squarefree"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/FibonacciPrimes.lean",
  "open": [
   "fib_primes_infinite",
   "fib_primes_infinite.variant"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/335.lean",
  "open": [
   "erdos_335"
  ],
  "earlier": "no_progress, tractability 1: The statement is a characterization question: a set equality with a sorry'd answer. IsErdos335Pair matches the stated conventions: A and B lie in {1,2,...}, the densities exist and are positive, and d(A+B) = d(A)+d(B) also exists.\n- **Already in the file.** The literal circle-rotation reading is degenerate (countable null X_A, X_B), and that is proved there. Periodic examples (|X+Y| = |X|+|Y| in Z/mZ) are proved too.\n- **Literature.** Ackelsberg–Richter (arXiv:2604.12864) give an inverse theorem under extra hypotheses: d(A)+d(B) < 1, B meets every residue class, and density along a subsequence. That is not a full characterization.\n- **Assessment.** No flaw found; the characterization is out of reach in a day."
 },
 {
  "file": "Wikipedia/Fuglede.lean",
  "open": [
   "FugledeConjecture.variants.dim_1"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Goormaghtigh.lean",
  "open": [
   "goormaghtigh_conjecture"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/62.lean",
  "open": [
   "erdos_62",
   "erdos_62.variants.aleph0",
   "erdos_62.variants.finite_collection",
   "erdos_62.variants.finite_collection_aleph0"
  ],
  "claims": [
   "pull request 11352 (open, 2026-12-22, barislabs): chore(ErdosProblems/62): link the Palomar entry for `erdos_62.variants.large_girth` [erdos_62.variants.large_girth] https://github.com/google-deepmind/formal-conjectures/pull/11352"
  ],
  "earlier": "no_progress, tractability 1: This is the infinitary question of whether two graphs of chromatic number aleph_1 share a 4-chromatic subgraph. I checked the formalization of all five open statements (chromaticCardinal, IsContained, girth for finite H with chi=4) and found no flaw. finite_collection is trivial for n=0 (take K_4) and follows from de Bruijn-Erdos compactness for n=1. The n=2 case is the problem itself. From memory, not re-verified: uncountably chromatic graphs contain all finite bipartite graphs (Erdos-Hajnal) and all long enough odd cycles (Erdos-Hajnal-Shelah 1974), so a common 3-chromatic subgraph always exists. I considered refuting large_girth with shift graphs, which would need their C_4-free finite subgraphs to be 3-colourable. Even that would only work under extra hypotheses such as CH, so I did not pursue it. No resolution found."
 },
 {
  "file": "ErdosProblems/634.lean",
  "open": [
   "erdos_634"
  ],
  "earlier": "no_progress, tractability 1: The question asks for all n such that some triangle can be cut into n congruent triangles. The formalization is faithful: Mathlib's simplex interior and closedInterior, side-length multisets, and pairwise interior-disjointness, which excludes reordered duplicates. 0 is excluded and 1 is included. The full answer set is still unknown. Known members include k^2, k^2+m^2, 3k^2 and 6k^2, plus sporadic values such as 28 (OEIS A005792 comment); this list is from memory and that comment. Recent progress, all preprints: Beeson-Rosu (arXiv:2607.23453, 2026) classify prime N as 2, 3 or N = 1 mod 4. Zhang (arXiv:2512.22696) gives constructions for the six sporadic 120-degree cases and only conjectures they are complete. Beeson-Zhang (arXiv:2604.01314) prove a rationality result. The classification is not complete."
 },
 {
  "file": "ErdosProblems/342.lean",
  "open": [
   "erdos_342.parts.i",
   "erdos_342.parts.ii",
   "erdos_342.parts.iii"
  ],
  "claims": [
   "issue 2120 (closed, 2026-02-02, franzhusch): Erdős Problem 342: Ulam's Sequence: Properties and Asymptotic Behavior https://github.com/google-deepmind/formal-conjectures/issues/2120"
  ]
 },
 {
  "file": "Wikipedia/Hall.lean",
  "open": [
   "hall_conjecture",
   "weak_hall_conjecture"
  ],
  "claims": [
   "issue 10391 (open, 2026-12-12, steven-khimba): Track abc consequences for weak Hall, Erdős 935 (iii) and all four Erdős 936 variants [weak_hall_conjecture] https://github.com/google-deepmind/formal-conjectures/issues/10391"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/IntegerFactorization.lean",
  "open": [
   "isPolyTime_primeFactorsList"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/LehmerTotient.lean",
  "open": [
   "lehmer_totient"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/LychrelNumbers.lean",
  "open": [
   "no_lychrel_numbers_base10",
   "isLychrel10_196"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/MinimalPrime.lean",
  "open": [
   "base_seventeen_f19_family_minimal_prime_question"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/MontgomeryPairCorrelationConjecture.lean",
  "open": [
   "montgomery_pair_correlation_conjecture",
   "montgomery_pair_correlation_conjecture.variants.general_interval"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/PrimeTriplets.lean",
  "open": [
   "prime_triplets"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/PrimesAndPerfectSquares.lean",
  "open": [
   "infinite_prime_sq_add_one"
  ],
  "claims": [
   "issue 10470 (closed, 2026-12-13, devsoniclk): PrimesAndPerfectSquares: add Iwaniec's 1978 almost-prime result as a solved variant [infinite_prime_sq_add_one] https://github.com/google-deepmind/formal-conjectures/issues/10470"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/PrimorialPrime.lean",
  "open": [
   "infinitely_many_primorial_primes",
   "infinitely_many_primorial_primes.variants.kummer",
   "infinitely_many_primorial_primes.variants.composite",
   "infinitely_many_primorial_primes.variants.composite_euclid",
   "infinitely_many_primorial_primes.variants.composite_kummer"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/QuasiperfectNumbers.lean",
  "open": [
   "exists_quasiperfect"
  ],
  "claims": [
   "issue 4998 (closed, 2026-08-15, Kuberwastaken): Wikipedia/BetrothedNumbers: `same_parity_betrothed` omits `m ≠ n`, so it is satisfied by a quasiperfect number [exists_quasiperfect] https://github.com/google-deepmind/formal-conjectures/issues/4998"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/RationalDistanceProblem.lean",
  "open": [
   "rational_distance_problem"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ReconstructionConjecture.lean",
  "open": [
   "reconstruction_conjecture",
   "edge_reconstruction_conjecture"
  ],
  "second": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q07', files })
