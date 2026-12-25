export const meta = {
  name: 'math-swarm-q03',
  description: 'Open-problem queue, slice q03 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/237531.lean",
  "open": [
   "totient_between_twin_primes"
  ]
 },
 {
  "file": "OEIS/237657.lean",
  "open": [
   "conjecture_1"
  ]
 },
 {
  "file": "OEIS/282192.lean",
  "open": [
   "prime_squarefree_semiprime_sums"
  ]
 },
 {
  "file": "OEIS/354971.lean",
  "open": [
   "longest_run"
  ]
 },
 {
  "file": "OEIS/371823.lean",
  "open": [
   "T_sub_two"
  ]
 },
 {
  "file": "OEIS/391791.lean",
  "open": [
   "optimal_opening"
  ]
 },
 {
  "file": "OEIS/399998.lean",
  "open": [
   "total_and_asymptotic"
  ]
 },
 {
  "file": "OEIS/401735.lean",
  "open": [
   "color_le_diagonal_max"
  ]
 },
 {
  "file": "OEIS/5385.lean",
  "open": [
   "safe_prime_between"
  ]
 },
 {
  "file": "Wikipedia/BellPrimes.lean",
  "open": [
   "infinite_bell_primes"
  ]
 },
 {
  "file": "Wikipedia/BochnerRieszConjecture.lean",
  "open": [
   "bochner_riesz_conjecture",
   "bochner_riesz_conjecture₃"
  ]
 },
 {
  "file": "Wikipedia/EternalDomination.lean",
  "open": [
   "eternal_domination_boxProd"
  ]
 },
 {
  "file": "Wikipedia/GeodeticGraph.lean",
  "open": [
   "strongly_regular_geodetic_infinite",
   "strongly_regular_geodetic_not_moore"
  ]
 },
 {
  "file": "Wikipedia/LebesgueUniversalCovering.lean",
  "open": [
   "lebesgue_universal_covering_problem"
  ]
 },
 {
  "file": "Wikipedia/NonInnerAutomorphism.lean",
  "open": [
   "berkovich_non_inner_automorphism_order_p"
  ]
 },
 {
  "file": "Wikipedia/OverfullConjecture.lean",
  "open": [
   "overfull_conjecture"
  ]
 },
 {
  "file": "Wikipedia/PalindromicPrime.lean",
  "open": [
   "infinitude_question"
  ]
 },
 {
  "file": "Wikipedia/SeymourSecondNeighborhoodConjecture.lean",
  "open": [
   "seymour_second_neighborhood_conjecture"
  ],
  "claims": [
   "pull request 10409 (open, 2026-12-12, markprizmic1-source): Seymour's second neighbourhood conjecture: add OpenAI reference (kept research open) [seymour_second_neighborhood_conjecture] https://github.com/google-deepmind/formal-conjectures/pull/10409"
  ]
 },
 {
  "file": "Wikipedia/SzymanskiConjecture.lean",
  "open": [
   "szymanski_conjecture"
  ]
 },
 {
  "file": "OEIS/5479.lean",
  "open": [
   "lucas_primes_ending_in_seven"
  ],
  "second": true
 },
 {
  "file": "Arxiv/0912.2382/CurlingNumberConjecture.lean",
  "open": [
   "curling_number_conjecture"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. k is the sSup of the bounded nonempty set of repetition counts, with k >= 1 for nonempty S. S(n+1) appends k(S n), and the conjecture asks for some m >= 0 with k(S S0 m) = 1, which matches Chaffin-Sloane Conjecture 1 ('eventually reaches 1'). The general conjecture is open. MathWorld reports a 2026 partial result by T. B. Hughes (Zenodo 10.5281/zenodo.25109017; Palomar PALOMAR-2026-12-15-000004-v1), proving the conjecture when the initial sequence avoids the block (2,3,2,2,2,3) and giving structure of any counterexample. I did not verify it. Famous hard problem; no attempt."
 },
 {
  "file": "Arxiv/1003.1454/BaseSequences.lean",
  "open": [
   "base_sequence_conjecture"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. aperiodicAutocorrelation(a,k) is the sum of a_i a_{i+k} (zipWith with drop k). Lags k = 1..n are required, and lags >= n+1 vanish automatically. The lengths are n+1, n+1, n, n with +-1 entries, and n = 0 is trivially satisfiable. This is the base sequence conjecture BS(n+1,n) for all n >= 0, which is stronger than the Hadamard conjecture according to Djokovic. Known for n <= 38 (Djokovic 2010) and for Golay numbers. No newer resolution was found. Open; no attempt."
 },
 {
  "file": "Arxiv/1102.5727/CostasArray32.lean",
  "open": [
   "costas_array_32"
  ],
  "earlier": "no_progress, tractability 1: The formal statement is exists f : Equiv.Perm (Fin 32), IsCostas f, where IsCostas requires the integer displacement vectors (j-i, f j - f i) for i<j to be pairwise distinct. This is the standard Costas definition and I found no formalization flaw. Status check: orders 32 and 33 are still the smallest orders with no known Costas array. The Welch, Lempel-Golomb and Taylor variant constructions miss 32, and exhaustive enumeration is far out of reach at this order. No attempt beyond the status check, since an unguided search would not succeed. Next step suggested: Only a new algebraic construction or a massive, structured computer search could settle it. Not a good target for this swarm."
 },
 {
  "file": "Arxiv/1311.1679/SonarSequences.lean",
  "open": [
   "sonar_sequence_conjecture"
  ],
  "earlier": "no_progress, tractability 1: The statement is: for every m>0 there is f : Fin m -> Fin m whose integer displacement vectors are pairwise distinct, i.e. an m x m sonar sequence. The formalization is faithful. Known constructions cover many m. Costas arrays exist for m ≤ 31. The quadratic construction i -> i^2 mod p for i = 0..p gives (p+1)-column sonar sequences on p symbols, covering m = p and m = p+1, so m = 32 via p = 31. The exponential Welch construction covers m = p-1. So every m ≤ 32 holds, but m = 33 is not covered by these facts and the general statement is open. The general case would need a construction valid for all m, which has been missing since Golomb-Taylor. Next step suggested: A formal proof for small m (for example m ≤ 32 by explicit witnesses checked with decide) is possible but gives no research progress. The general case needs a new construction."
 },
 {
  "file": "Arxiv/1601.03081/UniqueCrystalComponents.lean",
  "open": [
   "crystals_components_unique"
  ],
  "claims": [
   "pull request 10585 (open, 2026-12-15, synsis): feat(Arxiv/1601.03081): Vieta-Pell characterization and uniqueness variants for crystals [crystals_components_unique] https://github.com/google-deepmind/formal-conjectures/pull/10585"
  ],
  "earlier": "partial, tractability 3: The formal statement (an odd n=ab with 2(a+1)(b+1) | (a+b)^2+(ab+1)^2 has a unique {a,b}) is faithful to the Abrate-Barbero-Cerruti-Murru conjecture. It is not proved, but I made progress. (1) Exact reformulation: with N=n+1 and S=a+b, crystal ⇔ S | N and (N/S+1) | S. Then N = w·C·(C+1) with C = N/S odd, w = S/(C+1) = (a+b)^2/((a+1)(b+1)), and gcd((a+1)/2,(b+1)/2) = 1, so a ≠ b. (2) Vieta descent classifies crystals as consecutive terms of u_{m+1} = (w-2)u_m - u_{m-1} + 2 (the paper's Theorem 5). A new integrality lemma: w divides x+y-1, so c = xy/(x+y-1) is an integer and (n+1)/2 = w·c·(2c-1). Equivalently, triples (β,c,α) with αβ = c(c-1) and c | α+β-1. (3) Size bound w ≤ (C+3)/2, with equality exactly for the m=3 family. (4) Exhaustive exact verification: no two decompositions for any n < 2·10^27. This covers 4,955,383 chain pairs with m ≥ 4 checked against each other and against the closed-form m=3 family, after brute-force cross-checks from the definition up to 10^7. Weaker conditions such as (a+b) | (n+1) alone do admit non-unique factorizations (e.g. 2015), so the full condition matters. A proof seems to need uniform Diophantine control of collisions between chain families, e.g. w(w-1)(2w-3) = v(v-1)(v-2)(2v^2-6v+3). Next step suggested: Compute the genus and the integral points of the m=3 vs m=4 collision curve w(w-1)(2w-3) = v(v-1)(v-2)(2v^2-6v+3), e.g. in Magma or Sage. Then look for a uniform argument across chain-index pairs, e.g. via the gcd constraint gcd(C(C+1), C'(C'+1)) ≥ 2C'(C'+1)/(C+3) for any collision."
 },
 {
  "file": "Arxiv/1602.03722/BinaryGolayLengths.lean",
  "open": [
   "binary_golay_other_lengths"
  ],
  "claims": [
   "issue 8149 (closed, 2026-11-21, derekste): Formalize Binary Golay pair lengths outside the known multiplicative family [binary_golay_other_lengths] https://github.com/google-deepmind/formal-conjectures/issues/8149"
  ],
  "earlier": "no_progress, tractability 0: The statement is: exists a binary Golay pair (positive length, ±1 entries, aperiodic autocorrelations cancelling at every lag 1..n-1) whose length is not of the form 2^a 10^b 26^c. The formalization is faithful. The empty pair is excluded by 0 < a.length, and zipWith/drop gives the correct aperiodic autocorrelation. This is Schmidt's Question 5.2.4. It is open and widely believed false: Eliahou-Kervaire-Saffari exclude lengths with a prime factor ≡ 3 mod 4, and Borwein-Ferguson found no new lengths up to 100. Proving it needs a new length (believed nonexistent). Disproving it needs a full classification. Both are out of reach. The 'length 106' results in the literature concern periodic Golay pairs, not this statement."
 },
 {
  "file": "Arxiv/1803.05205/NonrationalFourPolytopes.lean",
  "open": [
   "firsching_four",
   "firsching_four.variants.lower",
   "firsching_four.variants.upper"
  ],
  "earlier": "no_progress, tractability 1: Definitions checked: IsVertexSet means full-dimensional with extreme points exactly V; Faces is the nonempty exposed faces ordered by inclusion (l = 0 gives the whole polytope), and an order isomorphism of these is combinatorial equivalence; rationality is coordinatewise in Q. All three open statements (the least nonrational vertex count, 11 not in vertexCounts, some n <= 14 in vertexCounts) are open research questions. The known interval is [11, 15]: rationality is known up to 10 vertices, and Folkerts constructed a nonrational example with 15. No newer result was found. Next step suggested: None feasible in a day."
 },
 {
  "file": "Arxiv/1903.07334/CirculantButson.lean",
  "open": [
   "circulant_butson_conjecture"
  ]
 },
 {
  "file": "Arxiv/1907.07733/QuantumMDS.lean",
  "open": [
   "quantum_mds"
  ],
  "claims": [
   "pull request 10338 (merged, 2026-12-12, derekste): feat(Arxiv): Length bound for stabilizer quantum MDS codes https://github.com/google-deepmind/formal-conjectures/pull/10338"
  ],
  "earlier": "no_progress, tractability 1: Formalization checked. Algebra (ZMod p) F with p prime forces char F = p and a unique algebra structure. The trace-symplectic form is nondegenerate over F_p, so |C-perp| = q^{2n}/|C|. For k = 0 the size condition forces C = C-perp and the distance is the minimum nonzero weight. The QMDS conditions (n+2 = k+2d, |C| q^k = q^n, self-orthogonality, minimum distance) and the exception [[q^2+2, q^2-4, 4]]_q for even q match Huber-Grassl Conjecture 12. Known cases: d = 3, from Huber-Grassl's bound n <= q^2+d-2, and q in {2,3} (Ball-Gamboa-Lavrauw). The general case amounts to an MDS conjecture for additive (F_p-linear) self-orthogonal codes over F_{q^2}; it is open, and no counterexample or proof was found. Next step suggested: The d = 4 case for odd q may follow from Thas's pseudo-arc bound; the general case is out of reach."
 },
 {
  "file": "Arxiv/2106.03214/StabilizerRank.lean",
  "open": [
   "superpolynomial_stabilizer_rank"
  ],
  "claims": [
   "issue 8163 (closed, 2026-11-21, derekste): Formalize Superpolynomial magic-state stabilizer rank [superpolynomial_stabilizer_rank] https://github.com/google-deepmind/formal-conjectures/issues/8163"
  ],
  "earlier": "no_progress, tractability 0: Definitions checked. stabilizerFunction (support t+U, phase i^{l(x) mod 2} (-1)^{q(x)}) is exactly the Dehaene-De Moor and Van den Nest normal form of stabilizer states up to global phase. magicState is T^{(x)n} with its normalization removed. HasStabilizerDecomposition r means rank <= r, and the statement is superpolynomial growth of the stabilizer rank of T^{(x)n}. This is a well-known open problem: only modest polynomial lower bounds are known (Peleg-Shpilka-Volk and follow-ups), against exponential upper bounds. No resolution was found. Next step suggested: None feasible in a day."
 },
 {
  "file": "Arxiv/2107.12475/CollatzLike.lean",
  "open": [
   "CollatzLike"
  ],
  "claims": [
   "pull request 8370 (open, 2026-11-27, ezzasdf): feat(ErdosProblems/406): add the strong (exact classification) form [CollatzLike] https://github.com/google-deepmind/formal-conjectures/pull/8370",
   "issue 8369 (open, 2026-11-27, ezzasdf): Erdős 406: add the strong (exact classification) form [CollatzLike] https://github.com/google-deepmind/formal-conjectures/issues/8369"
  ],
  "earlier": "no_progress, tractability 0: Erdős's ternary conjecture: 2^n has a digit 2 in base 3 for every n > 8. The formal statement `2 ∈ Nat.digits 3 (2^n)` for 8 < n is faithful; the exceptions n = 0, 2, 8 sit at or below the cutoff. It is still open. Stérin–Woods show it is equivalent to a small Turing machine not halting. Lagarias and Saye give partial and computational results, and recent searches turned up no resolution. No attack was attempted, since this is a famous hard problem. Next step suggested: None realistic; any progress would need new ideas in digit dynamics."
 },
 {
  "file": "Arxiv/2110.04263/MultiplicativePersistence.lean",
  "open": [
   "multiplicative_persistence_conjecture"
  ],
  "claims": [
   "issue 7184 (closed, 2026-10-12, derekste): Formalize the multiplicative persistence conjecture https://github.com/google-deepmind/formal-conjectures/issues/7184"
  ],
  "earlier": "no_progress, tractability 0: The multiplicative persistence conjecture: every n reaches a single digit within 11 iterations of the digit-product map. `digitProduct` sends 0 to 0 and n+1 to the product of its decimal digits. The statement ∀ n, ∃ k ≤ 11, digitProduct^[k] n < 10 is faithful: numbers containing a 0 digit go to 0, and 277777788888899 shows the bound 11 is sharp. Brier et al. prove only the odd-target case. The general conjecture, open since Sloane (1973), remains open. Next step suggested: None realistic."
 },
 {
  "file": "Arxiv/2210.16661/PeriodicCostas.lean",
  "open": [
   "golomb_taylor_conjecture"
  ],
  "earlier": "no_progress, tractability 1: The Golomb–Taylor conjecture: a Costas permutation is singly periodic (every cyclic shift of positions is Costas) if and only if it is Welch. I checked the formalization:\n- IsCostas uses distinct integer displacement vectors.\n- IsWelch requires n+1 prime, α of order n, and f(i)+1 = α^(i+c).\n- Welch implies singly periodic, because shifts only change c.\n- The Welch class is closed under horizontal and vertical flips (α^(-1), and -1 = α^(n/2)).\n- n = 1, 2 hold, and n = 3 has no singly periodic arrays, consistent with the conjecture.\n\nStatus: open. Rubio–Torres (2022) call it still open. Muratović-Ribić–Pott–Thomson–Wang (2015) proved the stronger-hypothesis circular version. Nonexistence of singly periodic arrays for odd n > 1 and n ∈ {8,14,20} is reported in the literature; I did not re-verify it. Next step suggested: None realistic in a day; small-n checks are already covered by the full Costas enumeration up to order 29."
 },
 {
  "file": "Arxiv/2211.10788/LucasFibonacciSumPrimes.lean",
  "open": [
   "infinitely_many_lucas_fibonacci_sum_primes"
  ],
  "earlier": "no_progress, tractability 0: Are there infinitely many primes of the form F_n + L_{n+1} = 2F_n + F_{n+2} = F_{n+1} + 3F_n? The sequence starts 1, 4, 5, 9, 14, 23, ... and follows the Fibonacci recurrence. The formalization is faithful. Its invariant G_{n}^2 - G_{n-1}G_{n+1} is ±11, which is not a square, so there is no algebraic factorization. Primes appear (5, 23, 37, 97, 157, 1741, ...), so there is no covering obstruction. Proving infinitely many primes is as hard as the Fibonacci-primes problem. Open. Next step suggested: None realistic."
 },
 {
  "file": "Arxiv/2211.15847/PeriodicTilingConjecture.lean",
  "open": [
   "continuous_periodic_tiling_conjecture_dim_two"
  ],
  "claims": [
   "pull request 7745 (closed, 2026-11-02, Sanexxxx777): feat(Arxiv/2211.15847): add the periodic tiling conjecture https://github.com/google-deepmind/formal-conjectures/pull/7745",
   "issue 10599 (closed, 2026-12-15, Svyable): A finite test for a common translation set in the periodic tiling file https://github.com/google-deepmind/formal-conjectures/issues/10599"
  ],
  "earlier": "no_progress, tractability 1: The continuous periodic tiling conjecture in ℝ^2 (Greenfeld–Tao Question 10.2). The formalization is faithful:\n- AETiles asks that almost every point is covered by exactly one translate.\n- A positive-measure bounded tile forces A to be locally finite, so there is no measure-theoretic pathology.\n- EuclideanFullyPeriodic means periods forming a full-rank lattice.\n\nStatus: open. A 2025 survey (arXiv 2509.25576) lists it as open. It is known for topological disks (Kenyon), convex tiles, and rational polygonal tiles (arXiv 2408.02151). According to the file it fails in ℝ^3 (OAI26). Searches found no 2026 resolution for ℝ^2. Next step suggested: None realistic in a day."
 },
 {
  "file": "Arxiv/2303.02832/IteratedHarmonic.lean",
  "open": [
   "iteratedHarmonic_intCast_iff"
  ],
  "earlier": "no_progress, tractability 1: Statement: for j >= 2 and n >= 1, h_j(n) = sum_{k<=n} 1/(k h_1(k)...h_{j-1}(k)) is an integer if and only if n = 1. The Lean recursion D_0 = 1, D_{j+1} = D_j * h_j (so h_0(k) = k and D_1(k) = k) matches the paper. All h_j(k) > 0, so Lean's division by zero never arises, and n = 0 is correctly excluded. Faithful. The conjecture of Ash, Ash, Ash and Plaza is open, with only numerical evidence. A Theisinger-style argument fails. For j = 2, v_2(H_k) = -floor(log_2 k), so every term 1/(k H_k) is 2-adically integral. Other primes would need control of the p-adic valuations of numerators of harmonic numbers, which is notoriously out of reach. Size arguments cannot help either, since h_2(n) grows like log log n and so passes every integer."
 },
 {
  "file": "Arxiv/2306.13319/KochenSpeckerMinimum.lean",
  "open": [
   "kochen_specker_minimum"
  ],
  "claims": [
   "issue 10385 (closed, 2026-12-12, derekste): Formalize Minimum size of a real three-dimensional Kochen–Specker system [kochen_specker_minimum] https://github.com/google-deepmind/formal-conjectures/issues/10385"
  ],
  "earlier": "no_progress, tractability 1: Value question: the least n such that some n vectors in R^3 form a Kochen-Specker system in the original sense, where the pair rule applies to every orthogonal pair. The file leaves answer := sorry. The formalization is faithful. Known bounds are 25 <= answer <= 31. The upper bound is the Conway-Kochen 31-vector system. The lower bound 24 is from Li-Bright-Ganesh (SAT plus computer algebra, arXiv:2306.13319), and Li-Ganesh (arXiv:2611.35799) raise it to a certified 25. Finding the exact value needs a very large certified SAT computation, far beyond this run's budget. No progress."
 },
 {
  "file": "Arxiv/2309.09788/VanDamHaemersConjecture.lean",
  "open": [
   "van_dam_haemers_conjecture"
  ],
  "earlier": "no_progress, tractability 0: Statement: the number of isomorphism classes of graphs on n vertices that are determined by their adjacency spectrum, divided by 2^C(n,2)/n!, tends to 1. In other words, almost all graphs are determined by their spectrum. The denominator is asymptotic to the number of unlabelled graphs, so the formalization is faithful. This is the major open van Dam-Haemers conjecture. The best known results show only exponentially many spectrum-determined graphs (Koval-Kwan, arXiv:2309.09788), far from a proportion tending to 1. No progress."
 },
 {
  "file": "OEIS/6450.lean",
  "open": [
   "superprime_firoozbakht"
  ],
  "second": true
 },
 {
  "file": "OEIS/6716.lean",
  "open": [
   "finite_squares"
  ],
  "second": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q03', files })
