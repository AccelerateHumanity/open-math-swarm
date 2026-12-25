export const meta = {
  name: 'math-swarm-q04',
  description: 'Open-problem queue, slice q04 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/7377.lean",
  "open": [
   "greatest_exponent"
  ],
  "second": true
 },
 {
  "file": "Arxiv/2312.06629/IteratedPrimeMaps.lean",
  "open": [
   "loops_unbounded",
   "every_period_occurs"
  ],
  "claims": [
   "issue 10044 (closed, 2026-12-10, Arav-Bhandari): Add arXiv 2312.06629: loops and periods of an iterated prime map https://github.com/google-deepmind/formal-conjectures/issues/10044"
  ],
  "earlier": "no_progress, tractability 2: Two statements about Das's maps phi_k (x -> x + k for prime x, otherwise its largest prime factor): the number of loops is unbounded in k, and every period l >= 2 occurs from a prime start. In Lean, 0 and 1 map to 0, but loops start at x >= 2 and orbits from x >= 2 stay >= 2, so the formalization is faithful. I checked witnesses by hand for l = 2..10: for example l = 5 with k = 5 (2 -> 7 -> 12 -> 3 -> 8 -> 2), l = 7 with k = 9 (2 -> 11 -> 20 -> 5 -> 14 -> 7 -> 16 -> 2), and l = 10 with k = 6. I also proved a rigidity lemma. Every loop with at least two distinct primes, which is every loop of length >= 3, is determined, k included, by its pattern of prime runs and multipliers. So each pattern gives one fixed primality check with no free parameter. Only the 2-cycles {q, q+k} (q | k, 1 + k/q q-smooth) come in families. Both statements therefore need simultaneous primality or smoothness phenomena of Dickson/Schinzel type, which current methods cannot reach. Next step suggested: Use the rigidity lemma to enumerate patterns and find the smallest-k witness for each l up to about 100, as numerical evidence and for Lean instance proofs by decide. For loops_unbounded, search for k with many prime divisors q such that 1 + k/q is q-smooth."
 },
 {
  "file": "OEIS/95017.lean",
  "open": [
   "lesser_twin_in_each_interval"
  ],
  "second": true
 },
 {
  "file": "OEIS/98550.lean",
  "open": [
   "below_diagonal_density"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Andrica.lean",
  "open": [
   "andrica_conjecture",
   "andrica_conjecture.large_n"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/CollatzConjecture.lean",
  "open": [
   "collatz_conjecture",
   "not_isMCycle_101",
   "no_nontrivial_collatz_cycles"
  ],
  "claims": [
   "pull request 8966 (open, 2026-12-01, Aollarve): feat(Arxiv/1909.03562): add Tao's Collatz log-density theorem and open natural-density problem https://github.com/google-deepmind/formal-conjectures/pull/8966",
   "pull request 10480 (closed, 2026-12-13, anotb): feat(Wikipedia/CollatzConjecture): add the 1/2^2^2560 positive-density bound with a Palomar proof https://github.com/google-deepmind/formal-conjectures/pull/10480"
  ],
  "second": true
 },
 {
  "file": "Arxiv/2603.22010/BollobasMeir.lean",
  "open": [
   "bollobas_meir",
   "bollobas_meir_three"
  ],
  "earlier": "no_progress, tractability 1: Both targets are faithful formalizations of the adjusted Bollobas-Meir TSP conjecture: bollobas_meir (k >= 4, bound 2*k^(k/2)) and bollobas_meir_three (k = 3, bound 2^(7/2)). Status: open for every k > 2. Gordeev (arXiv 2603.22010) proves c_k = k^(k/2)(2+o(1)) and c_k <= 2e(k+1)k^(k/2). Balogh-Clemen-Dumitrescu (arXiv 2310.02839) gave the k = 3 counterexample to the original constant. For k = 4, the antipodal pair and the 16-cell both reach exactly 32 = 2*4^2, so the bound is tight and leaves no slack for a counterexample."
 },
 {
  "file": "Arxiv/2604.17847/FibonacciTotient.lean",
  "open": [
   "exists_prime_rankOfApparition_dvd_pisanoPeriod"
  ],
  "claims": [
   "issue 9858 (closed, 2026-12-09, Arav-Bhandari): Add converse conjecture on totients of Fibonacci numbers (arXiv 2604.17847) https://github.com/google-deepmind/formal-conjectures/issues/9858"
  ],
  "earlier": "no_progress, tractability 1: This is Conjecture 4.4 of Goel (arXiv 2604.17847). pisanoPeriod and rankOfApparition are defined by sInf. For a prime q both sets are nonempty, so the sInf = 0 convention does not bite. The formalization looks faithful. Small cases hold (q=3 with p=7, q=5 with p=11). The paper's check up to 50,000 gives no finite method. One structural remark: for a Wall-Sun-Sun prime q the class 0 lies automatically in S(q). The conjecture would then need F_{pi(q)} to have a prime factor congruent to 1 mod q, and no argument for that is known. It is open, with no resolution found."
 },
 {
  "file": "Wikipedia/DiscreteLogarithm.lean",
  "open": [
   "isPolyTime_discreteLogDecision"
  ],
  "claims": [
   "pull request 5423 (open, 2026-09-10, henrykmichalewski): Add two quadratic lower bounds and three number-theoretic polynomial-time questions https://github.com/google-deepmind/formal-conjectures/pull/5423"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ExponentPair.lean",
  "open": [
   "exponent_pair_conjecture"
  ],
  "second": true
 },
 {
  "file": "Arxiv/2606.11069/RuzsaNumbers.lean",
  "open": [
   "extremalSets_different_card",
   "extremalSets_largestGap_small",
   "extremalSets_even_proportion"
  ],
  "earlier": "no_progress, tractability 1: The three targets (extremalSets_different_card, extremalSets_largestGap_small, extremalSets_even_proportion) formalize empirical conjectures about extremal sets for the Ruzsa numbers R_m from Ding-Li-Li-Niu-Zhao (arXiv 2606.11069). They conjecture R_m = 6 for m >= 40. Sandor-Yang give R_m >= 6 for m >= 36, and arXiv 2607.06167 gives an upper bound of 128. All three are open. The definitions (sInf-based ruzsaNumber, gap, evenProportion) look faithful, and simple counting constraints do not force the parity balance. No resolution found."
 },
 {
  "file": "Arxiv/math.0608009/DixmierConjecture.lean",
  "open": [
   "dixmier_conjecture.variants.dimension_one",
   "dixmier_conjecture.variants.dimension_two"
  ],
  "claims": [
   "issue 10837 (open, 2026-12-19, TWildberger): Formal disproof in Lean 4.36.0: Two-Dimensional Dixmier Conjecture (Arxiv.math.0608009.dixmier_conjecture.variants.dimension_two) [dixmier_conjecture.variants.dimension_two] https://github.com/google-deepmind/formal-conjectures/issues/10837"
  ],
  "earlier": "no_progress, tractability 0: Open targets are DixmierConjectureFor K 1 and K 2, over any field K of characteristic 0: every K-algebra endomorphism of A_1(K) or A_2(K) is bijective. I checked FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean. It is the free algebra on Fin n ⊕ Fin n modulo [x_i,x_j]=[y_i,y_j]=0, [x_i,y_j]=0 for i≠j, and x_i y_i = y_i x_i + 1, which is the standard presentation of A_n(K). Bijective is the same as automorphism. The formalization is faithful, with no edge-case flaw. Status: DC_1 is Dixmier's 1968 Problem 1. A. Zheglov claimed a proof in 2024 (arXiv:2410.06959), but it is not accepted. Kanel-Belov and Fedorov (arXiv:2610.33919, Oct 2026) say they could not fully follow it, and they prove only the conditional implication JC_2 ⇒ DC'_1. DC_2 implies JC_2, which is open. The 2026 counterexamples (Alpöge's JC_3 map, Long's non-automorphic endomorphism of A_4) do not reach n = 1 or 2. This is a famous open problem, so no attempt was made. Next step suggested: None feasible short of resolving JC_2-level problems. Independent verification of Zheglov's arXiv:2410.06959 is the only route that could change the status of DC_1."
 },
 {
  "file": "Wikipedia/FrobergConjecture.lean",
  "open": [
   "froberg_conjecture",
   "froberg_conjecture.variants.infinite_field"
  ],
  "second": true
 },
 {
  "file": "Arxiv/math.0703548/FarrellJonesConsequences.lean",
  "open": [
   "projective_module_isStablyFree",
   "bass_conjecture_integral_domain"
  ],
  "earlier": "no_progress, tractability 1: (1) projective_module_isStablyFree. I checked Mathlib's Module.IsStablyFree (Mathlib/Algebra/Module/StablyFree/Basic.lean). It requires a finite free N with M × N free, so the Eilenberg swindle does not make the statement trivial. The statement is therefore exactly the vanishing of the reduced K_0 of ℤ[G] for every torsion-free G, which is open. It is known for groups satisfying K-theoretic Farrell-Jones (hyperbolic, CAT(0), and others). No counterexample was found. The 2026 flood of group-ring counterexamples (char-p direct finiteness for torsion-free hyperbolic groups, Mghirbi-Douglas arXiv:2611.04599; Kadison-Kaplansky and Baum-Connes counterexamples in the OpenAI math release) does not give a nonzero reduced K_0 of ℤ[G]. The hyperbolic examples satisfy Farrell-Jones. (2) bass_conjecture_integral_domain is BLR08 Conjecture 0.6 for all commutative domains R, including positive characteristic. Literature update: an OpenAI preprint (The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture, Sep 24 2026, github.com/openai/math) claims the complex group-ring Bass conjecture for every group. That claim is unrefereed. Through a finite-coefficient embedding into ℂ it would give the char-0, infinite-order part of the formal statement. The positive-characteristic part is not covered. The classical Frobenius trace argument, T(e) = Φ^k(T(e)), reduces that part to infinite-order h conjugate to h^{p^j}, and it is open in general.  Next step suggested: The docstring of bass_conjecture_integral_domain could cite the OpenAI complex-Bass preprint as settling the char-0 infinite-order case, if it is verified. The remaining open core is positive characteristic: infinite-order h with h conjugate to h^{p^j}."
 },
 {
  "file": "Wikipedia/HappyBase.lean",
  "open": [
   "happy_bases"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/Lemoine.lean",
  "open": [
   "lemoine_conjecture",
   "lemoine_conjecture_extension",
   "sun_prime_add_pronic_conjecture"
  ],
  "claims": [
   "issue 10596 (closed, 2026-12-15, Viking78Bot): feat(Wikipedia/Lemoine): add Chen P_2, Sun pronic-prime variants, and cube-rough semiprime API [lemoine_conjecture, lemoine_conjecture_extension, sun_prime_add_pronic_conjecture] https://github.com/google-deepmind/formal-conjectures/issues/10596"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/PiltzDivisorProblem.lean",
  "open": [
   "piltz_divisor_problem"
  ],
  "second": true
 },
 {
  "file": "Arxiv/math.9812089/HigherOrderCarmichael.lean",
  "open": [
   "infinite_carmichaelOfOrder",
   "infinite_carmichaelOfOrder_two",
   "infinite_rigidCarmichaelOfOrder_two"
  ],
  "claims": [
   "issue 9388 (closed, 2026-12-06, pudepiedj): Add Howe's higher-order Carmichael numbers (arXiv:math/9812089) https://github.com/google-deepmind/formal-conjectures/issues/9388"
  ],
  "earlier": "no_progress, tractability 1: The definitions match Howe's Theorem 1 criterion. r=1 gives Korselt's condition p-1 | n-1. r=2 gives n ≡ 1 or p mod p^2-1. The rigid order-2 condition is p^2-1 | n-1 for all p | n. Squarefree, composite and n>1 are all enforced. The formalization is faithful. Infinitude for any m ≥ 2, including m = 2 and the rigid variant, is open. Howe (2000) has only heuristics. Searches found no proof through 2026. Related theorems do not control p-1 and p+1 at the same time, which is exactly the obstruction Howe describes: Zheng 2022 ((-1,1)-Carmichael numbers, p+1 | n-1 only), Wright's elliptic Carmichael numbers, Larsen, Larsen-Wright 2025. An AGP-style proof would need many primes p with both p-1 and p+1 dividing a smooth L, which is beyond current sieve results. Polynomial (Chernick-type) families would only give results conditional on prime k-tuples. Next step suggested: It would need a new sieve input: many primes p ≤ x with p^2-1 dividing a smooth modulus L. No concrete attack is available."
 },
 {
  "file": "Wikipedia/PostCorrespondenceProblem.lean",
  "open": [
   "pcp_three_decidable",
   "pcp_four_decidable"
  ],
  "second": true
 },
 {
  "file": "Paper/AcyclicEdgeColoringConjecture.lean",
  "open": [
   "acyclic_edge_coloring_conjecture"
  ],
  "earlier": "no_progress, tractability 0: Faithful. I checked FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean. The colour classes partition E(G), each class is a matching (IsProperEdgeColouring), the union of any two classes is acyclic, and Δ+2 colours are used, for every finite simple graph. The empty graph and other edge cases behave correctly. This is the Fiamčík / Alon-Sudakov-Zaks Δ+2 conjecture. It is open in general: known for Δ ≤ 3 and for various special classes, and general bounds are still a constant factor times Δ. Searches found no 2026 resolution. Next step suggested: Famous open problem. No targeted attack."
 },
 {
  "file": "Paper/AlonJaegerTarsiConjecture.lean",
  "open": [
   "alon_jaeger_tarsi_conjecture",
   "alon_jaeger_tarsi_conjecture.variants.prime_field",
   "alon_jaeger_tarsi_conjecture.variants.f5"
  ],
  "earlier": "no_progress, tractability 1: Faithful. It asks for x and Ax both nowhere zero, for invertible A over F with |F| ≥ 4. n = 0 is vacuous, and the F_3 sharpness example is in the file. Status: Alon-Tarsi (1989) settle all non-prime fields, and Nagy-Pach (JEMS 2025) settle |F| > 61 with |F| ≠ 79. That leaves the primes 5 ≤ p ≤ 61 and p = 79 open in arbitrary dimension. For F_5 only small dimensions are known: n ≤ 7 by earlier work, and an unrefereed Aug 2026 preprint (preprints.org 202608.1194) claims n = 8. The general, prime-field and F_5 variants are all open. Exhaustive or random search cannot settle all n. Next step suggested: No feasible attack for arbitrary n over F_5."
 },
 {
  "file": "Paper/BaranyLarmanColoredTverbergConjecture.lean",
  "open": [
   "barany_larman_colored_tverberg_conjecture"
  ],
  "earlier": "no_progress, tractability 1: Faithful. The permutations σ_c encode a partition of the (d+1)·r coloured points into r rainbow (d+1)-sets whose convex hulls share a point x. d, r ≥ 1, and repeated points are allowed, as in the source. Status: known for d ≤ 2 (Bárány-Larman), r = 2 (Lovász), r+1 prime (Blagojević-Matschke-Ziegler, JEMS 2015) and r prime (Soberón's topological version, arXiv:2609.37876, Sep 2026, which implies the affine case). Soberón also shows the BMZ method does not extend to prime powers. Open when r and r+1 are both composite and d ≥ 3; the first such case is r = 8, d = 3. Searches found no 2026 resolution. Next step suggested: Composite r with r+1 composite (r = 8, d = 3) would need a non-topological or new equivariant method. Nothing tractable within a day."
 },
 {
  "file": "Wikipedia/SelfAvoidingWalk.lean",
  "open": [
   "self_avoiding_walk_closed_form",
   "connectiveConstant_integerLattice",
   "saw_critical_exponent",
   "saw_critical_exponent_dim_four",
   "saw_universality",
   "cN_two_eighty"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ShubSmaleTauConjecture.lean",
  "open": [
   "shub_smale_tau_conjecture"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/SophieGermainDensity.lean",
  "open": [
   "sophie_germain_asymptotic"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/TightClosure.lean",
  "open": [
   "isWeaklyFRegular_localization"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/WagstaffPrime.lean",
  "open": [
   "infinitely_many_wagstaff_primes"
  ],
  "second": true
 },
 {
  "file": "Paper/GonekConjecture.lean",
  "open": [
   "gonek_conjecture"
  ],
  "earlier": "no_progress, tractability 0: The formalization looks faithful. gonekSum sums 1/|zeta'(rho)|^2 over critical-line zeros with 0 < Im <= T; under the RH hypothesis these are all the zeros in that range. The target is the asymptotic (3/pi^3) T, using IsEquivalent at atTop. The hypothesis is Mathlib's RiemannHypothesis plus simplicity of all zeros in the critical strip. Gonek's conjecture is open even conditionally; the best known is the Milinovich–Ng lower bound (3/(2 pi^3) - o(1)) T. Next step suggested: None. Famous open problem."
 },
 {
  "file": "Paper/KoldobskyDiscreteSlicing.lean",
  "open": [
   "koldobsky_discrete_slicing_linear",
   "koldobsky_discrete_slicing_general_lattice"
  ],
  "earlier": "no_progress, tractability 1: Both statements (the ℤ^n version and the general-lattice version) are faithful. The general-lattice version is equivalent to the ℤ^n one by the change of variables T⁻¹. The spanning hypothesis forces vol(K) ≥ 2^n/n!, so neither statement is degenerate. The volume is Lebesgue measure on EuclideanSpace, and ncard is finite because K is compact. Best known results: an O(n^3 log^2 n) upper bound (Freyer–Henk, PAMS 2024, using the Reis–Rothvoss flatness bound); O(n) only when vol(K) ≤ c^{n^2} (Regev 2016); and an Ω(n) lower bound from the cross-polytope (Alexander–Henk–Zvavitch 2017). I found no 2025–2026 linear bound or counterexample. The conjecture is open. Next step suggested: None feasible."
 },
 {
  "file": "Wikipedia/WieferichPseudoprime.lean",
  "open": [
   "exists_composite_wieferich_pseudoprime"
  ],
  "second": true
 },
 {
  "file": "Wikipedia/ZarembaConjecture.lean",
  "open": [
   "zaremba_conjecture",
   "zaremba_conjecture.variants.exact",
   "hensley_conjecture"
  ],
  "claims": [
   "pull request 5219 (closed, 2026-08-31, henrykmichalewski): Add Zaremba's conjecture [zaremba_conjecture] https://github.com/google-deepmind/formal-conjectures/pull/5219"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/1168.lean",
  "open": [
   "erdos_1168"
  ],
  "claims": [
   "issue 1992 (closed, 2026-02-01, franzhusch): Erdős Problem 1168: Partition Relation for ℵ_{ω+1} Without GCH https://github.com/google-deepmind/formal-conjectures/issues/1992"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/162.lean",
  "open": [
   "erdos_162"
  ],
  "claims": [
   "issue 397 (closed, 2025-07-16, mo271): Erdős Problem 162 https://github.com/google-deepmind/formal-conjectures/issues/397"
  ],
  "second": true
 },
 {
  "file": "Paper/PoonenQuadraticPeriodicPoints.lean",
  "open": [
   "poonen_conjecture",
   "poonen_conjecture.variants.preperiodic_bound"
  ],
  "earlier": "no_progress, tractability 0: Both statements are faithful. quadMap c z = z^2 + c on Q, and Function.minimalPeriod is 0 for non-periodic points, so 'minimalPeriod <= 3 for all c, z' is exactly Poonen's Conjecture 1. IsPreperiodic means the forward orbit is finite. The bound encard <= 8 on finite rational preperiodic points matches Poonen's Corollary 1, which gives 9 in P^1(Q) counting infinity. Sharpness checked by hand. For c = -29/16: the 3-cycle -1/4 -> -7/4 -> 5/4, their other preimages 1/4, 7/4, -5/4, and +-3/4 (which map to -5/4) give 8 points, and further preimages are irrational. For c = -21/16: fixed points 7/4 and -3/4, the 2-cycle 1/4 <-> -5/4, and preimages -7/4, 3/4, -1/4, 5/4 give 8 points. Periods 4 and 5 are excluded (Morton; Flynn-Poonen-Schaefer), period 6 only conditionally on BSD (Stoll 2008), and Hutz-Ingram checked heights up to 10^8. A web search found no unconditional period-6 result or full proof. The preperiodic bound would imply no rational cycles of length > 8, which is also open. Famous open problem. Next step suggested: None within reach."
 },
 {
  "file": "ErdosProblems/282.lean",
  "open": [
   "erdos_282",
   "erdos_282.variants.general",
   "erdos_282.variants.sq"
  ],
  "claims": [
   "issue 5634 (closed, 2026-09-11, tadamcz): ErdosProblems/282: `greedyUnitFractionRem` reuses denominators; `variants.graham` quantifies outside answer [erdos_282.variants.graham] https://github.com/google-deepmind/formal-conjectures/issues/5634",
   "pull request 7716 (open, 2026-11-01, ilpauzner): feat(ErdosProblems/282): disprove `variants.graham` [erdos_282.variants.graham] https://github.com/google-deepmind/formal-conjectures/pull/7716",
   "Open Math Agents (lefttosolve.com) 203759 (Lean proof there uses a flaw or a placeholder answer of the formal statement; the real question is not settled by it, 2026-12-12): The formal-conjectures statement is a value question with a `sorry` placeholder answer; the proof only supplies `OMA.answer` and proves the statement with it. OMA.answer = {(x,A) | x ≤ 0 ∨ ∃ finite s, x = Σ_{n∈s} 1/n, s ⊆ A ⊆ allowed s}, where allowed s is exactly the set of denominators the greedy step would not pick: this restates 'the greedy algorithm terminates with expansion s'. It does not characterise the terminating pairs in independent terms and says nothing on the main question (odd denominators). Per the review rules an answer that re-encodes the asked quantity solves nothing. [erdos_282.variants.general] https://github.com/lefttosolve2/open-math-agents/pull/203759",
   "Open Math Agents (lefttosolve.com) 5168 (settled there by a Lean proof; their review: already known before, 2026-11-27): The statement faithfully asks whether the greedy algorithm (distinct denominators, per Bloom's clarification in the forum) terminates whenever Graham's representability condition holds for denominators ≡ a (mod d). The disproof is a genuine counterexample: x = 1/119, a = 1, d = 3, where gcd(119, 3) = 1 so x is representable. An explicit 6-step invariant keeps the greedy remainder positive forever. The file's own header says it is a port of Ilia Pauzner's counterexample, which already exists as a Lean disproof (credited 'using Gemini') in his public formal-conjectures fork. So the result is not original to this PR. Pauzner's counterexample is unpublished and not on erdosproblems.com, and I co [erdos_282.variants.graham] https://github.com/lefttosolve2/open-math-agents/pull/5168"
  ],
  "second": true
 },
 {
  "file": "Books/AnalysisOfBooleanFunctions/Degree1Weight.lean",
  "open": [
   "degree_1_weight_conjecture"
  ]
 },
 {
  "file": "Other/AdamConjecture.lean",
  "open": [
   "adam_conjecture.variants.tournament"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. IsTournament means loopless with exactly one arc per pair. numDirectedCycles counts cyclic permutations that follow arcs, which is one per directed cycle. The conjecture is open per Open Problem Garden and Thomassen 2023. Reduction proved and used: reversing arc u→v changes the cycle count by N(u,v) − 1 − N(v,u), where N counts simple paths. Exhaustive check: every non-transitive tournament on ≤ 8 vertices has an arc whose reversal decreases the cycle count. This covers all isomorphism classes for n ≤ 7 (counts 1, 2, 4, 12, 56, 456, matching OEIS A000568) and all 58368 one-vertex extensions for n = 8. In every size the worst case is a decrease of exactly 1. All circulant tournaments on Z_n for odd n ≤ 13 also satisfy it, including Paley QR_7 and QR_11, by large margins. The dynamic program was cross-checked against brute-force cycle counts. This is evidence only, not a resolution; the general case remains open. Next step suggested: Extend the exhaustive check to n=9 (191536 classes; needs a compiled implementation). A theoretical attack should look for an arc-selection rule that generalizes the 3-cycle argument (an arc u→v with d+(v) ≥ d+(u))."
 },
 {
  "file": "ErdosProblems/287.lean",
  "open": [
   "erdos_287",
   "erdos_287.variants.prime_conjecture"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/345.lean",
  "open": [
   "erdos_345"
  ],
  "claims": [
   "pull request 6015 (closed, 2026-09-15, clok0114-droid): feat(ErdosProblems): add statement of Erdős Problem 345 [erdos_345] https://github.com/google-deepmind/formal-conjectures/pull/6015"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/365.lean",
  "open": [
   "erdos_365.parts.ii"
  ],
  "claims": [
   "issue 374 (closed, 2025-07-15, mo271): Erdős Problem 365 https://github.com/google-deepmind/formal-conjectures/issues/374",
   "issue 694 (closed, 2025-10-05, mo271): Erdős Problem 365 https://github.com/google-deepmind/formal-conjectures/issues/694"
  ],
  "second": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q04', files })
