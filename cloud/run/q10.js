export const meta = {
  name: 'math-swarm-q10',
  description: 'Open-problem queue, slice q10 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "Arxiv/1104.1579/CunninghamChain.lean",
  "open": [
   "infinitely_many_firstKind_chains",
   "infinitely_many_secondKind_chains"
  ],
  "claims": [
   "issue 4755 (closed, 2026-08-05, derekste): Formalize the Cunningham-chain infinitude conjectures https://github.com/google-deepmind/formal-conjectures/issues/4755"
  ],
  "earlier": "no_progress, tractability 1: The statements say that for every k>0 infinitely many primes p start a first-kind chain (p, 2p+1, 4p+3, ...) of exact length k, and likewise for the second kind (2q-1). Exact length means the first k terms are prime and term k is not. There is no backward-maximality condition, which matches the paper's forward definition, so the formalization is fine. Natural-number truncation is irrelevant because p is at least 2. The case k=1 is easy. Dirichlet gives infinitely many primes p ≡ 1 mod 3, and then 2p+1 is divisible by 3 and composite. For the second kind, primes p ≡ 2 mod 3 make 2p-1 divisible by 3. For k ≥ 2 the statement implies infinitely many Sophie Germain primes (first kind) or infinitely many primes p with 2p-1 prime (second kind). Both are open, so the full statements are open. Next step suggested: Only the k=1 case is formalizable now, via Dirichlet (Nat.setOf_prime_and_eq_mod_infinite or similar). k ≥ 2 needs a breakthrough on prime patterns."
 },
 {
  "file": "Arxiv/2209.04540/SpectralSetsAndWeakTiling.lean",
  "open": [
   "exists_nowhereDense_spectralSet"
  ],
  "claims": [
   "issue 5228 (closed, 2026-08-31, tadamcz): Likely misformalization in `Arxiv/2209.04540/SpectralSetsAndWeakTiling.lean` [isSpectral_right_of_product_of_convexBody] https://github.com/google-deepmind/formal-conjectures/issues/5228",
   "issue 3523 (closed, 2026-03-12, aditya-ramabadran): Spectral Set, Product spectrality with convex factor https://github.com/google-deepmind/formal-conjectures/issues/3523",
   "issue 3520 (closed, 2026-03-12, aditya-ramabadran): Bounded nowhere dense spectral set existence https://github.com/google-deepmind/formal-conjectures/issues/3520",
   "issue 6457 (closed, 2026-09-22, tadamcz): Arxiv/2209.04540/SpectralSetsAndWeakTiling: `exists_nowhereDense_spectralSet` asks for an example in every dimension `d ≥ 2`, not in some dimension [exists_nowhereDense_spectralSet] https://github.com/google-deepmind/formal-conjectures/issues/6457"
  ],
  "earlier": "no_progress, tractability 1: The file has two open statements.\n\n**Problem 7.1 (KLM).** Is there a bounded, measurable, nowhere dense spectral set of positive measure in dimension d ≥ 2? It is formalized as the existence (positive) answer.\n- Topological nowhere density is the right notion here. Intersecting with the measure support changes a set only by a null set, so the formal version is equivalent to essential nowhere density.\n- The expected answer is negative. It is proved negative only for d = 1 (Iosevich–Kolountzakis: spectral sets in ℝ multi-tile).\n- So a proof of the expected answer would refute this formal statement.\n\n**Problem 7.2 for general n.** If A is a convex body and A × B is spectral, must B be spectral? It is known for n = 1, 2 (Greenfeld–Lev) and n = 3 (Kitamura 2026, Lean). General n is open.\n\nThe definitions are faithful: isSpectral requires positive finite measure, orthogonality and a complete span, and the product is built on coordinate blocks. Searches found no resolution of either problem. Next step suggested: Check whether Kitamura's n = 3 argument uses only facts that hold in every dimension (Venkov–McMullen structure of tiling polytopes, plus the weak-tiling method)."
 },
 {
  "file": "Paper/HartshorneConjecture.lean",
  "open": [
   "harthshorne_conjecture"
  ],
  "claims": [
   "issue 8549 (open, 2026-11-28, dumdave-tech): Statements whose type depends on sorryAx through a definition (audit of main) [harthshorne_conjecture] https://github.com/google-deepmind/formal-conjectures/issues/8549"
  ],
  "earlier": "no_progress, tractability 0: The formalization matches the conjecture. Splitting requires F to be isomorphic to a coproduct of two vector bundles, neither isomorphic to F. Since ranks add, both summands must be line bundles, so the formal conclusion is equivalent to F splitting as a sum of two line bundles on P^n_C. Hartshorne's 1974 Conjecture 6.3 (rank-2 bundles on P^n split for n >= 7) is open. Next step suggested: None."
 },
 {
  "file": "Paper/Homogenous.lean",
  "open": [
   "homogeneousSpace_exists_inj_tendsto",
   "firstCountableTopology_of_countablyMonolithicSpace",
   "countablyMonolithicSpace_card_lt"
  ],
  "claims": [
   "issue 5699 (closed, 2026-09-11, tadamcz): Paper/Homogenous: `countablyMonolithicSpace_exists_nhds_generated_countable`: ω-monolithic, not monolithic https://github.com/google-deepmind/formal-conjectures/issues/5699",
   "Open Math Agents (lefttosolve.com) (Lean proof merged there, not reviewed): a Lean proof (or disproof) of this statement is merged there; it has no review verdict yet [homogeneousSpace_exists_surjective] https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Homogeneous.homogeneousSpace_exists_surjective.lean",
   "Open Math Agents (lefttosolve.com) 135009 (settled there by a Lean proof; their review: faithful to the source, 2026-12-02): The statement is faithful to Arhangel'skii, 'Selected old open problems in general topology' (2013), Problem 17: 'Is it true that every nonempty monolithic compact space is first-countable at some point?' (no homogeneity assumption, unlike Problems 15-16), with monolithic as nw(Y) <= d(Y) for every subspace Y. The ZFC disproof takes the downward-closed chains of the tree of sequences alpha+1 -> omega_1 (alpha < omega_1) as a closed subspace of a Cantor cube: every chain has omega_1 one-step extensions or uncountable cofinality, so no point has countable character, while closures of sets of size kappa embed in 2^kappa. The known positive case needs countable tightness, which this compactum la [monolithicSpace_exists_nhds_generated_countable] https://github.com/lefttosolve2/open-math-agents/pull/135009"
  ],
  "earlier": "no_progress, tractability 1: This file holds Arhangel'skii's 2013 Problems 13–17. I checked the definitions. HomogeneousSpace is standard. CountablyMonolithicSpace asks that the closure of every countable set be metrizable. density and networkWeight both include + aleph0, so MonolithicSpace is not vacuous: discrete and second-countable spaces satisfy it. Edge cases are handled: X empty in Problem 14, and Nonempty in Problem 17. Searches found no resolution of any of the five problems. Problem 14 is tied to van Douwen's question about homogeneous compacta mapping onto beta N. For Problem 16, de la Vega's bound |X| <= 2^{t(X)} does not suffice, because omega-monolithic compacta can have uncountable tightness. These are set-theoretic topology problems and may even be independent of ZFC. Next step suggested: None in a day."
 },
 {
  "file": "Paper/IrvingLeatherStableMatchings.lean",
  "open": [
   "irving_leather_pow_two",
   "irving_leather_growth_rate"
  ],
  "earlier": "no_progress, tractability 1: The StableMarriage definitions are standard: complete strict preferences, blocking pairs, stable perfect matchings. irvingLeatherCount matches OEIS A005154 (1, 2, 10, 268, 195472, ...), and no truncated subtraction occurs. The pow_two statement holds for k = 0, 1, 2, since M(1) = 1, M(2) = 2 and M(4) = 10 (Eilers 1999). k = 3 (is M(8) = 268?) is unknown. 2026 preprints report M(5) = 16, M(6) = 48 and M(7) = 85, with n >= 8 open. On the growth-rate variant: disjoint union of instances gives M(m+n) >= M(m) M(n), so by Fekete the first limit exists and equals sup M(n)^{1/n}. The variant is therefore equivalent to M(n) <= 2.28014^{n+o(n)}. That is open; the best known upper bound is 2.999^n (Kawarabayashi–Wada–Yoneda 2026). No progress. Next step suggested: A heuristic search over structured 8x8 instances (for example Latin-square preferences with reversed women's lists) for more than 268 stable matchings would disprove pow_two at k = 3. The chance of success is low."
 },
 {
  "file": "Paper/LatinTableau.lean",
  "open": [
   "LatinTableauConjecture"
  ],
  "claims": [
   "pull request 11680 (open, 2026-12-24, AIandLabor): feat(Paper/WidePartitionConjecture): formalize the wide partition conjecture https://github.com/google-deepmind/formal-conjectures/pull/11680"
  ],
  "earlier": "no_progress, tractability 1: The statement is faithful to the CDS (chromatic difference sequence) colourability form of the Chow–Fan–Goemans–Vondrák Latin tableau conjecture. The cells are adjacent iff they share a row or column. indepNumK is a well-defined maximum on a finite graph, and the k = 0 and empty-diagram cases are fine. Chow–Tiefenbruck (EJC 32(2) #P2.48, 2025; arXiv:2408.04086) verified it for all shapes inside a 12×12 box and proved it for the first four parts of the type. The full conjecture is open. Small exhaustive searches cannot exceed the existing verification. Next step suggested: None feasible."
 },
 {
  "file": "Paper/PrimeTuples.lean",
  "open": [
   "prime_tuples_conjecture"
  ],
  "earlier": "no_progress, tractability 0: Faithful statement of Dickson's (prime k-tuples) conjecture for k >= 2, with a_i in N+ and b_i in N. Elaboration forces n : N (b i : N, and the PNat factor is coerced), and p : N via the divisibility. The hypothesis hab is exactly admissibility: for every prime p some n has p not dividing the product of the a_i n + b_i. It excludes gcd(a_i, b_i) > 1 and covering-system obstructions such as n(n+1). Identical forms are allowed but harmless. The instance k = 2, a = (1,1), b = (0,2) is admissible (for p = 3 take n = 2) and gives the twin prime conjecture, so the formal statement is at least as hard as twin primes. The k = 1 case (Dirichlet) is excluded by hk. Famous open problem. Next step suggested: None; it implies the twin prime conjecture."
 },
 {
  "file": "Paper/ReedOmegaDeltaChi.lean",
  "open": [
   "reed_omega_delta_chi_conjecture",
   "reed_omega_delta_chi_conjecture_for_finite_graphs"
  ],
  "earlier": "no_progress, tractability 1: Both statements are faithful. Finite version: chi : ENat, while omega = cliqueNum and Delta = maxDegree are N and are coerced into ENat by the binop elaborator. 2 chi <= omega + Delta + 2 is equivalent to chi <= ceil((omega + Delta + 1)/2). Infinite version: ecliqueNum is the sup of finite clique sizes and emaxDegree is the sup of neighborSet.encard. If Delta is infinite the inequality is trivial. If Delta is finite, chi is finite and by de Bruijn-Erdos equals the max over finite subgraphs, whose omega and Delta are no larger, so the infinite version is equivalent to the finite one. The empty graph gives 0 <= 2. Reed's conjecture remains open. It is known for line graphs, quasi-line graphs and claw-free graphs (King-Reed and others) and for Delta = 6, omega = 2 (formalized Dec 2026). A web search found no full proof. Next step suggested: None realistic; only further special cases (e.g. other small (Delta, omega) pairs) look in reach."
 },
 {
  "file": "Paper/RingelConjecture.lean",
  "open": [
   "ringel_conjecture"
  ],
  "earlier": "no_progress, tractability 1: Faithful. The statement asks for 2n+1 vertex embeddings V into Fin(2n+1) of a tree T with n edges, with pairwise edge-disjoint images whose supremum is the complete graph. IsTree forces V nonempty with n+1 vertices, so the embeddings exist; edge counts match (n(2n+1)); n = 0 is trivially true since K_1 has no edges. It is the full Ringel conjecture for every n. Proved for all sufficiently large n (Montgomery-Pokrovskiy-Sudakov, GAFA 2021; Keevash-Staden 2025) with a non-explicit threshold, and for trees on at most 35 vertices via graceful labelings (Fang). The intermediate range is open, and a web search found no 2025-26 completion. Not decidable by feasible computation. Next step suggested: None realistic; it would need an explicit, small threshold from the absorption proofs."
 },
 {
  "file": "Books/BugeaudDistributionModuloOne/IntDistanceDistribution.lean",
  "open": [
   "problem_10_1",
   "problem_10_2",
   "problem_10_3",
   "waldschmidt"
  ],
  "earlier": "no_progress, tractability 0: All four statements (10.1, 10.2, 10.3 and Waldschmidt) are faithful and famous open problems. 10.1 is Hardy's question for transcendental alpha; allowing alpha < -1 adds nothing, since ||xi alpha^n|| = ||xi |alpha|^n||. 10.2 (||e^n|| does not tend to 0) is a special case of a negative answer to 10.1. Writing e^n = m + delta, 10.3 is equivalent to a polynomial lower bound ||log m|| >> m^{-C}, which is Mahler's question. The best known bound is of the form e^{-c n log n}. Waldschmidt's form correctly starts at n >= 2 (at n = 1 it would be false), and the file's test lemma shows it implies 10.3. distToNearestInt = |x - round x| is the usual ||x||. There is no realistic approach."
 },
 {
  "file": "Books/BugeaudDistributionModuloOne/Problem10_61.lean",
  "open": [
   "problem_10_61"
  ],
  "earlier": "no_progress, tractability 1: Faithful. IsPisot includes integers b >= 3, and there the statement is easy: the base-b digits of xi lie in {0, b-1}, so {xi b^n} never enters (1/b, (b-1)/b). For general Pisot alpha I checked the standard reduction: xi alpha^n is congruent mod 1 to B_n - sum_{j<n} eps_{n-j} t_j, where B_n lies in C(alpha) and t_j = sum over the other conjugates of (alpha_i - 1) alpha_i^j. Box-counting the sumset C(alpha) - W then gives the covering criterion log2/log(alpha) + log2/log(1/rho) < 1 in every degree. But this is already Theorem C(i) of Stephan (2026), as I confirmed from the preprint text, and A(alpha) < 1 forces alpha > 2^d. So every Pisot number with A >= 1, including all of (2,4] for units and everything near 2, stays open. Equivalently, the problem asks whether no shift-invariant measure of the two-sided 2-shift pushes forward to Lebesgue measure under the Hölder coding. A full answer needs a bound that holds uniformly over all such alpha. Nothing new to add."
 },
 {
  "file": "Mathoverflow/339137.lean",
  "open": [
   "mathoverflow_339137"
  ],
  "claims": [
   "pull request 10986 (open, 2026-12-20, andrw-r): feat(Mathoverflow/339137): coefficients of monic nonnegative factors of a 0-1 product lie in [0, 1] https://github.com/google-deepmind/formal-conjectures/pull/10986"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. IsZeroOne is coeffs ⊆ {1} over the nonzero coefficients. P and Q are monic with nonnegative coefficients. Constant terms are not fixed to 1, which is the natural generalization, and the file records a formal proof of equivalence with Green's Problem 28. The problem is still open. On MathOverflow, computer verification reaches deg R ≤ 66 (dzhang314, using Positivstellensatz certificates); earlier bounds were 26 (Alekseyev) and 32 (Mueller). Hare (arXiv:2307.07363) handles deg P ≤ 15. No counterexample and no proof is known."
 },
 {
  "file": "Mathoverflow/434111.lean",
  "open": [
   "restricted_prime_number_theorem",
   "restricted_prime_number_theorem.variants.even_subsequence"
  ],
  "earlier": "no_progress, tractability 0: The formalization is faithful. S n is the sum of the first n primes (nth Prime is 0-indexed), and piRestricted counts the k in [1, n] with S k prime. Both statements are Bateman–Horn-type asymptotics for the primes in a sparse, irregular sequence, far beyond current methods. S_n is odd only for even n. The heuristic constants 1/2 (all n) and 1 (even subsequence) are consistent with S_n being equidistributed modulo odd primes, since the walk with steps ±1 mod 3 mixes. MathOverflow 434111 has no answers."
 },
 {
  "file": "WrittenOnTheWallII/GraphConjecture40.lean",
  "open": [
   "conjecture40"
  ],
  "claims": [
   "issue 4702 (open, 2026-08-03, cozuya): GraphConjecture40 (WOWII #40): status note — equivalent deficiency form, bipartite case reduced to two finite lemmas, exhaustive verification to n = 1 https://github.com/google-deepmind/formal-conjectures/issues/4702"
  ],
  "earlier": "no_progress, tractability 2: The formal statement matches the register text: f is the largest induced forest, p the path cover number, b the largest induced bipartite subgraph (WOWII definitions 41, 12, 15), for connected G with n > 1. Status: open, pending review. L. Rutz sent a candidate proof on Dec 4, 2026, not yet reviewed. C. Ozols (Aug 2026) verified all connected graphs on <= 11 vertices and proved partial results (zenodo 10.5281/zenodo.21778700, github cozuya/wowii-conjecture-40). DeLaVina (2004) showed f >= b/2 + 1, which settles the case p(G) = 1. Several variants are formalized in Lean [Ch26]. I did no new work beyond this literature check. Next step suggested: Review Rutz's candidate proof when it is available, and Ozols's partial results; formalize whichever cases are settled."
 },
 {
  "file": "ErdosProblems/1030.lean",
  "open": [
   "erdos_1030"
  ],
  "claims": [
   "issue 1082 (closed, 2025-10-14, mo271): Erdős Problem 1030 https://github.com/google-deepmind/formal-conjectures/issues/1082",
   "issue 6534 (open, 2026-09-24, tadamcz): ErdosProblems/1030: `erdos_1030` requires R(k+1,k)/R(k,k) to converge, adding an open convergence claim to the posed lower bound [erdos_1030] https://github.com/google-deepmind/formal-conjectures/issues/6534",
   "pull request 8069 (open, 2026-11-18, weiscadence): fix(ErdosProblems/1030): state eventual bound, move limit form to variant [erdos_1030] https://github.com/google-deepmind/formal-conjectures/pull/8069"
  ],
  "earlier": "no_progress, tractability 0: The formalization is faithful. It asks for c > 0 and L > 1 + c with R(k+1,k)/R(k,k) -> L. Requiring the limit to exist matches the presupposition of the informal 'lim > 1 + c'. The Ramsey numbers are true values, as sInf of nonempty upward-closed sets. The problem is open: known results give only additive gaps R(k+1,k) - R(k,k) (BEFS89), far from a multiplicative 1 + c, and even existence of the limit is unknown. No progress."
 },
 {
  "file": "ErdosProblems/1035.lean",
  "open": [
   "erdos_1035"
  ],
  "earlier": "solved_in_literature, tractability 4: Claimed solved positively. Howe, Huffman, Kohlmeyer and Kruer ('Spanning hypercubes in graphs of high minimum degree', Dec 12, 2026, github.com/Ghuffy1/erdos-1035) give a Lean 4 proof (Erdos1035.lean) of a theorem whose statement I read as token-for-token identical to the FC statement, with c = 1/(2*10^250). Their own REPORT.md says the build succeeded with standard axioms only, at proof commit c57dc858. For n < 10^250 the proof uses Sauer-Spencer packing, which I checked: Delta(complement of G) < cN, and 2n*cN < N. For larger n it uses a random permutation of one parity class plus Hall's theorem, which I did not verify. A second formalization following the same argument is in 1337isnot1337/solved-conjectures. The formalization itself is faithful: IsContained with equal vertex counts means a spanning Q_n. Caveats: no peer review, and I did not build the Lean myself; I read the statement through a web fetch. Next step suggested: Build Erdos1035.lean at commit c57dc85 and check it against the FC statement (Comparator, or type_of% plus #print axioms)."
 },
 {
  "file": "ErdosProblems/1050.lean",
  "open": [
   "erdos_1050.variants.transcendental"
  ],
  "earlier": "no_progress, tractability 0: Transcendence of sum_{n>=1} 1/(2^n+t) for integers t != 0, t != -2^n (Erdos [Er88c]). Only irrationality is known (Borwein 1991/92). The hypotheses exclude exactly the degenerate cases (a vanishing denominator, and t=0 where the sum is 1). The formalization is faithful. Open, with no method in sight (unlike theta-type series, these are not modular values)."
 },
 {
  "file": "ErdosProblems/1087.lean",
  "open": [
   "erdos_1087"
  ],
  "claims": [
   "pull request 5859 (closed, 2026-09-12, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 1087 [erdos_1087] https://github.com/google-deepmind/formal-conjectures/pull/5859"
  ],
  "earlier": "partial, tractability 1: I checked the formalization against the scanned Erdős–Purdy 1971 paper (§4: quadruples where \"not all the six distances\" differ), and it is faithful. Rigorous partial result. Let I₃(P) be the number of isosceles 3-subsets (including collinear midpoint triples) and Q(P) the number of Guth–Katz distance quadruples. For |P| = n, (n-3)·I₃(P)/4 ≤ degenerateCount(P) ≤ (n-3)·I₃(P) + Q(P), with Q(P) = O(n^3 log n) by Guth–Katz. Consequences: (1) erdos_1087 is equivalent to the Erdős–Purdy isosceles-triangle question, I₃(n) = O(n^{2+ε}) for every ε > 0, which is open. (2) Unconditionally, f(n) = O(n^{1+κ+ε}) with κ = (11e-3)/(5e-1) ≈ 2.1365 (Pach–Tardos), so f(n) = O(n^{3.137}), improving the n^{7/2} bound. The part from two disjoint equal pairs has order Θ(n^3 log n). The argument combines known theorems and may be folklore; the problem page lists only the 1971 bounds, and its one forum post was unreadable. Next step suggested: The full statement now rests on the isosceles-triangle problem: prove I₃(n) ≤ n^{2+o(1)}, or find point sets with n^{2+c} isosceles triangles. The equivalence and the n^{3.137} bound could be formalized taking Guth–Katz and Pach–Tardos as axioms."
 },
 {
  "file": "ErdosProblems/1109.lean",
  "open": [
   "erdos_1109",
   "erdos_1109.variants.polylog"
  ],
  "claims": [
   "issue 1962 (closed, 2026-02-01, franzhusch): Erdős Problem 1109: Estimate f(N) for Squarefree Sumsets https://github.com/google-deepmind/formal-conjectures/issues/1962",
   "pull request 8421 (open, 2026-11-27, rotem4997): feat(ErdosProblems/1103): add Erdős Problem 1103 https://github.com/google-deepmind/formal-conjectures/pull/8421",
   "pull request 9549 (open, 2026-12-07, synsis): feat(ErdosProblems/1109): add Lean 4 formal proofs for `erdos_sarkozy_upper` and `erdos_sarkozy_lower` https://github.com/google-deepmind/formal-conjectures/pull/9549"
  ],
  "earlier": "no_progress, tractability 1: Formalization checked, no flaw. `≪` is `IsBigO atTop`. f N is a well-defined sSup: the set contains 0 (A = ∅) and is bounded by N. The N = 1 mismatch (f(1) = 1 vs (log 1)^C = 0) does not matter under atTop. Both erdos_1109 (f = O(N^ε) for all ε) and the polylog variant are open. Best bounds are Konyagin's (log N)^2 log log N ≪ f(N) ≪ N^{11/15+o(1)}. 2026 Zenodo notes by Yi Yu (N^{11/15}(log N)^C unconditionally, N^{2/3+ε} under Zhao's large-sieve conjecture) state that the N^{o(1)} question remains open. Next step suggested: None for this swarm; famous open problem."
 },
 {
  "file": "ErdosProblems/1113.lean",
  "open": [
   "erdos_1113",
   "erdos_1113.variants.filaseta_finch_kozek"
  ],
  "claims": [
   "issue 1966 (closed, 2026-02-01, franzhusch): Erdős Problem 1113: Sierpinski Numbers with No Finite Covering Set https://github.com/google-deepmind/formal-conjectures/issues/1966"
  ],
  "earlier": "no_progress, tractability 1: Formalization checked, no flaw. IsSierpinskiNumber requires k odd (so k = 0 is excluded) and k·2^n+1 composite (1 < · ∧ ¬prime) for all n ≥ 0. HasFinitePrimeCoveringSet is the standard notion, including n = 0. Both erdos_1113 (a Sierpiński number with no finite covering set) and the Filaseta–Finch–Kozek conjecture are open. Izotov's k = 734110615000775^4 is Sierpiński with no known covering set, but it is a perfect power, consistent with FFK. Proving it has no finite covering is open. No 2026 resolution found. Next step suggested: None; famous open problem."
 },
 {
  "file": "ErdosProblems/1178.lean",
  "open": [
   "erdos_1178"
  ],
  "claims": [
   "issue 2001 (closed, 2026-02-01, franzhusch): Erdős Problem 1178: Brown-Erdős-Sós Conjecture https://github.com/google-deepmind/formal-conjectures/issues/2001"
  ],
  "earlier": "no_progress, tractability 0: The formal statement matches the source. ex_r(n,v,e) is non-increasing in v for n ≥ v, so the threshold equals (r−2)e+3 exactly when two things hold. First, ex_r(n,(r−2)e+2,e) is not o(n²); this is known (Brown–Erdős–Sós 1973 give Ω(n²)). Second, ex_r(n,(r−2)e+3,e) = o(n²); this is the generalized Brown–Erdős–Sós conjecture. It is known for e = 3 (Ruzsa–Szemerédi for r = 3, Erdős–Frankl–Rödl for all r) and open for e ≥ 4, even the (7,4) case. Best partial results: Sárközy–Selkow, and Conlon–Gishboliner–Levanzov–Shapira (2023). This is a famous open problem. Next step suggested: None realistic in a day."
 },
 {
  "file": "ErdosProblems/1182.lean",
  "open": [
   "erdos_1182.variants.brandt_expects"
  ],
  "claims": [
   "pull request 5957 (closed, 2026-09-13, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 1182 https://github.com/google-deepmind/formal-conjectures/pull/5957",
   "pull request 8292 (open, 2026-11-25, laughingbear): feat(ErdosProblems/1182): add formal_proof links for variants.chvatal and F_ge_pred https://github.com/google-deepmind/formal-conjectures/pull/8292"
  ],
  "earlier": "no_progress, tractability 1: The formal statement brandt_expects (∀ᶠ n, 2n < F n ∧ F n < 6n) matches Brandt's expectation as recorded. The definitions of graphRamsey and F were checked. Known: n + ⌊(2n+1)/15⌋ ≤ F(n) (BEFRS80), and F(n) < 50n for large n (Nikiforov–Rousseau 2009, from 100-regular graphs). Brandt's method reportedly gives < 12n. Small values from BBH98 have F(n) < 2n for n = 3–10 and n = 12, but the claim is asymptotic, so no finite check decides it. Both inequalities are open; recent sparse-goodness results give only (1+O(1/k²))n edges. Next step suggested: None realistic in a day."
 },
 {
  "file": "ErdosProblems/1183.lean",
  "open": [
   "erdos_1183.parts.i",
   "erdos_1183.parts.ii"
  ],
  "claims": [
   "pull request 5954 (closed, 2026-09-13, stantheman0128): feat(ErdosProblems): formalise Erdős Problem 1183 https://github.com/google-deepmind/formal-conjectures/pull/5954"
  ],
  "earlier": "no_progress, tractability 2: Open statements: parts.i (f(n) = Theta(answer), monochromatic sublattices) and parts.ii (F(n) = Theta(answer), union-closed families). Both remain open. The current claimed bounds are all unrefereed. For f: ceil((n+1)/2) <= f(n) (SAT gives f(n) = ceil((n+1)/2) for n <= 10, and f(11) = f(12) = 7). Claimed upper bounds are f(n) <= (2+o(1)) n log2 n and 12 n log2(n+2)^2, and a uniformly random colouring has largest monochromatic sublattice (1+o(1)) n log2 n. So f(n) = n^{1+o(1)}, but whether f is Theta(n) or Theta(n log n) is open. For F: n^{(1-o(1)) log2 log2 n} <= F(n) <= n^{log2 n + O(log log n)} (the parts.iii conjunction is already marked solved). Here even the order of log F(n)/log n is open. Definitions check out: sSup is over a set that contains 0 and is bounded by 2^n, the ground set is Fin n, and the empty set is included. Remark: reading 'estimate F(n)' as Theta(answer) is far stronger than Erdős's question, because F is superpolynomial. This is a modelling choice, not a demonstrable flaw. Next step suggested: Decide whether some structured colouring keeps all monochromatic 2-dimensional grids (chain products C_a x C_b) at O(n), or prove an Omega(n log n) lower bound by choosing chains adaptively."
 },
 {
  "file": "ErdosProblems/1203.lean",
  "open": [
   "erdos_1203"
  ],
  "claims": [
   "pull request 8571 (open, 2026-11-28, frido22): Restore Erdős’s interval maximum in Problem 1203 https://github.com/google-deepmind/formal-conjectures/pull/8571"
  ],
  "earlier": "no_progress, tractability 1: The formal F(n) is ⨆_k ω(n+k)·loglog k/log k over ℕ. For each n the family is bounded above (ω(m) ≪ log m/loglog m, and the k ≤ 1 terms are 0 under Lean's conventions), so the iSup is the true supremum and Tendsto F atTop atTop is the faithful statement. Open. The Chinese remainder theorem (CRT) gives F(n) ≥ 1-o(1) for every n, and deterministic arguments based only on residues of n mod small primes seem stuck at that constant. Related results: Tao–Teräväinen (arXiv:2512.01739) give infinitely many n with ω(n+k) ≪ k for all k. Lau (arXiv:2604.15042) improves this to ω(n+k) ≪ log k for all k ≥ 2 and conjectures, via Cramér-type models, that this is essentially sharp. A disproof would need ω(n+k) ≪ log k/loglog k for all k, for infinitely many n. A rough random-model count I did suggests that is impossible, i.e. F(n) → ∞ is heuristically true. A proof would have to show that n+1, ..., n+(log n)^{A(n)} cannot all have few prime factors for any n, which is out of reach of sieve methods. Next step suggested: None feasible now. It would need lower bounds for max ω over short intervals that hold for every n."
 },
 {
  "file": "ErdosProblems/1206.lean",
  "open": [
   "erdos_1206.parts.i",
   "erdos_1206.parts.ii"
  ],
  "earlier": "no_progress, tractability 1: Both parts are faithful. Part ii (lower density) implies part i. Both are open. Garaev–Garayev–Konyagin (arXiv:2602.08807, 2026) only treat x^3+y^3=z^3+w^3 in short intervals [N, N+H]. Random deletion, using the known upper bounds on nontrivial solutions of x^3+y^3=z^3+w^3 up to N, only gives Sidon subsets of size N^{1-δ}. Even the conjectured count N^{1+o(1)} would give only N^{1-o(1)}, not ≫ N. Dense sets must avoid every dilate of every primitive solution. Valuation-parity sets block single patterns (e.g. the set where v_3(n) is even avoids all dilates of (1,12,9,10)), but not all patterns at once. One modelling note, not a demonstrable flaw: 'positive density' is formalized as positive lower density, the strongest reading. Next step suggested: None feasible now; it needs a structured dense set avoiding all taxicab-type solutions, or an obstruction."
 },
 {
  "file": "ErdosProblems/1210.lean",
  "open": [
   "erdos_1210",
   "erdos_1210.variants.er80_correction"
  ],
  "earlier": "no_progress, tractability 1: Both statements are faithful; I checked edge cases (a = 1, small n, m-n small) and they only fix the constant. Open. Eric Li (arXiv:2606.17955, 2026; abstract read, not checked further) proves the average order ∑_{n≤N} M(n) = e^{-γ} N loglog N + O(N), that M(n) ~ e^{-γ} loglog n for almost all n, and the pointwise bound M(n) ≤ (2+ε) loglog n, where M(n) is the maximal ∑1/(n-a). The uniform bound with constant 1 is not proved. The er80_correction variant reduces to ∑_{h≤H, n+h prime} 1/h ≤ loglog H + O(1) uniformly in n and H. For n ≥ H the set {h ≤ H : n+h prime} is admissible, so the left side is at most the largest ∑1/h over admissible subsets of [1,H]. Brun–Titchmarsh / Montgomery–Vaughan give constant 2. Constant 1 is a parity-barrier problem, and a disproof would need structure in prime constellations beyond Maynard–Tao. Next step suggested: None feasible; beating the constant 2 pointwise is the bottleneck."
 },
 {
  "file": "ErdosProblems/368.lean",
  "open": [
   "erdos_368.lower_bound",
   "erdos_368.upper_bound"
  ],
  "earlier": "no_progress, tractability 0: Formalization is faithful. F n = maxPrimeFac(n(n+1)), and `Real.log n ^ 2` parses as (log n)^2. The form 'for all n ≥ 1' is equivalent to the eventual form because F n ≥ 2 for n ≥ 1, so lower_bound says liminf F(n)/(log n)^2 > 0. upper_bound uses rpow and ∃ᶠ, meaning infinitely many n. Both statements are open. The best unconditional lower bound I know is Pasten's (Invent. Math. 2024), F(n) ≫ (log log n)^2 / log log log n. No infinite family of (log n)^C-smooth consecutive pairs is known; Schinzel's construction only gives n^{O(1/log log log n)}. The local erdosproblems database (entries dated to Dec 2026) lists the problem as open. No progress; at this depth only a status and formalization check was possible. Next step suggested: None feasible. A lower bound of order (log n)^2 is far beyond abc-strength methods, and the upper bound needs constructions of very smooth consecutive pairs."
 },
 {
  "file": "ErdosProblems/382.lean",
  "open": [
   "erdos_382.parts.i"
  ],
  "claims": [
   "pull request 8241 (open, 2026-11-24, mnn31): Erdős 382: add solved variant for an interval of width 17 [erdos_382.parts.ii] https://github.com/google-deepmind/formal-conjectures/pull/8241"
  ],
  "earlier": "no_progress, tractability 1: Formalization is faithful; LargestPrimeRepeated excludes the junk cases u = 0 and u = v = 1. A short rigorous reduction: the file shows v < 2u, and Sylvester–Schur (or Bertrand when u = H+1) gives that the largest prime P of a bad interval of length H = v-u ≥ 1 exceeds H+1. So P divides exactly one element m, P^2 | m, and P ≤ √v. Equivalently, part ii asks for runs of H+1 consecutive P-smooth integers containing a multiple of P^2. Also, erdos_383 for a given k implies parts.ii for that k (take u = p^2, v = p^2+k). Both parts are open. Tao (arXiv:2603.27990 v3, Sep 2026, Remark 6.2) records Ramachandra's bound H ≪ x^{1/2-c}. He also records Erdős–Graham's conjectures (1980, p. 73) that H ≪ x^{o(1)} and that arbitrarily long bad intervals exist, and says he does not make progress on them. Tao's Theorem 1.7 counts integers in bad intervals (problem #380), not interval lengths. No progress. Next step suggested: None feasible. Part i needs Cramér-strength prime-gap control. Part ii needs long runs of P-smooth numbers around a multiple of P^2, which polynomial-identity constructions cannot reach (they are limited by Prouhet–Tarry–Escott)."
 },
 {
  "file": "ErdosProblems/420.lean",
  "open": [
   "erdos_420.parts.i",
   "erdos_420.parts.ii",
   "erdos_420.parts.iii"
  ],
  "earlier": "no_progress, tractability 1: All three parts are faithful. For fixed k, F(k,n) = prod over m in (n,n+k] of (1 + 1/a(m)) + o(1), where a(m) = m/P(m). parts.i needs every interval of length (log n)^C to contain some m = a*p with a <= (log n)^{C-eps}, which is a prime-in-very-short-intervals problem far beyond Guth–Maynard and Baker–Harman–Pintz. parts.ii and iii (density) need control of exact prime and cofactor configurations in windows of length about log n. For disproving iii with a slowly growing f, the constraint floor f(n) <= log n forces each window length to persist over a range of n of length about e^k, so no gap in values can be forced. The EGIP96 result F(c log n, n) < 2 infinitely often rules out the obvious attempt to push all values above 2. A third-party report (erdosproblemaday) also lists all parts as open. Next step suggested: None feasible. A conditional proof of parts.i from Cramér's conjecture is routine but does not settle the formal statement."
 },
 {
  "file": "ErdosProblems/597.lean",
  "open": [
   "erdos_597.variants.finite"
  ],
  "claims": [
   "pull request 8967 (closed, 2026-12-01, ssmele): fix(ErdosProblems/597): add CH hypothesis to `erdos_597.variants.baumgartner` https://github.com/google-deepmind/formal-conjectures/pull/8967",
   "issue 8847 (open, 2026-12-01, Landinbik): Erdős 597: `erdos_597.variants.baumgartner` is not provable in ZFC (likely needs CH) https://github.com/google-deepmind/formal-conjectures/issues/8847",
   "pull request 9144 (open, 2026-12-02, miraleung): feat(ErdosProblems/597): link disproof of Erdos597.erdos_597 [erdos_597] https://github.com/google-deepmind/formal-conjectures/pull/9144",
   "Open Math Agents (lefttosolve.com) 5032 (settled there by a Lean proof; their review: already known before, 2026-11-28): A ZFC counterexample to the unrestricted (aleph_1-vertex) statement. The proof header says it formalizes Sections 2-3 of the 2026 preprint by Howe, Huffman, Kohlmeyer and Kruer. Alex Chengyu Li also posted a negative answer to the unrestricted part (via Baumgartner and Shelah) on erdosproblems.com on 2026-09-09. The finite-target variant is untouched. [erdos_597] https://github.com/lefttosolve2/open-math-agents/pull/5032"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. (ω_1)^(2:ℕ) is the ordinal ω_1·ω_1, and ω_1 * ω is Erdős's ω_1ω (ω copies of ω_1); K_{ℵ0,ℵ0}-freeness and #W ≤ ℵ_1 are encoded correctly. Both open statements (the main one and variants.finite) remain open. There is a registered Palomar entry only for the Baumgartner variant (PALOMAR-2026-12-06-000080: negative under CH, positive under MA_ℵ1). Easy observations: targets K_{1,ℵ1} and K_{1,ω} are positive, since countable blue degrees give countable chromatic number and ω_1^2 → (ω_1^2)^1_ω. A lead, not a result: that CH colouring has almost disjoint upward neighbourhoods Γ(x), at most one point per row. If it could be strengthened so that the blue graph is K_{2,ℵ0}-free (K_{2,ℵ0} is K4-free and K_{ℵ0,ℵ0}-free) or K4-free, erdos_597 or the finite variant would fail under CH and so be unprovable. I did not verify this. erdosproblems lists one forum proof claim, which I could not read. Next step suggested: Check whether Baumgartner's CH construction (repo ssmele/erdos597-baumgartner-independence, E597/CH.lean) can be made K_{2,ℵ0}-free or half-graph-free."
 },
 {
  "file": "ErdosProblems/628.lean",
  "open": [
   "erdos_628"
  ],
  "earlier": "no_progress, tractability 1: This is the Erdos-Lovasz Tihany conjecture, and the formalization is faithful. Splitting into s and its complement is equivalent to finding two disjoint subgraphs. The k=3 case is easy: a triangle-free 3-chromatic graph has an odd cycle of length >= 5, hence two disjoint edges. Known special cases include (3,3) (Brown-Jung), several small (a,b) pairs, quasi-line graphs and graphs with independence number 2. The general conjecture is a famous open problem, and I made no progress."
 },
 {
  "file": "ErdosProblems/660.lean",
  "open": [
   "erdos_660",
   "erdos_660.variants.Er75f"
  ],
  "claims": [
   "issue 2123 (closed, 2026-02-02, franzhusch): Erdős Problem 660: Distinct Distances in Convex Polyhedra https://github.com/google-deepmind/formal-conjectures/issues/2123"
  ],
  "earlier": "no_progress, tractability 1: Faithful under the 'total distinct distances' reading. IsPolyhedronVertices = ConvexIndependent plus full affine span, and is vacuous for n < 4. erdosproblems.com flags the source statement as 'ambiguous'. Prisms, antiprisms and bipyramids give n/2 + O(1) distances. Classifications of vanishing sums of roots of unity bound their extra coincidences by O(1). A heuristic says symmetric (orbit) constructions cannot go below about n/2: large orbits of finite subgroups of O(3) come from cyclic or dihedral groups, with point stabilizers of order <= 2, and distances ~ |G|/|Stab|^2. No construction with (1-ε)n/2 distances is known. No proof of even the weaker variant Er75f (>> n) is known. Open."
 },
 {
  "file": "ErdosProblems/820.lean",
  "open": [
   "erdos_820",
   "erdos_820.variants.log_log_exponent"
  ],
  "claims": [
   "pull request 8871 (open, 2026-12-01, miraleung): feat(ErdosProblems/820): prove erdos_820.variants.two_pow_upper [erdos_820.variants.two_pow_upper] https://github.com/google-deepmind/formal-conjectures/pull/8871",
   "Open Math Agents (lefttosolve.com) 10466 (settled there by a Lean proof; their review: already known before, 2026-11-28): Upper bound K(n) < exp(n^{(c+eps)/loglog n}) via a sieve and the divisor bound. Liam Price posted on 2026-07-16 a proof claim, with a Lean formalisation, that K(n) < exp(n^{(log 2+eps)/loglog n}). That claim answers this variant and predates the merge; van Doorn's forum comment refers to it. The formal statement matches the source question. [erdos_820.variants.two_pow_upper] https://github.com/lefttosolve2/open-math-agents/pull/10466"
  ],
  "earlier": "no_progress, tractability 1: erdos_820 is equivalent, via H_eq_three_iff, to gcd(2^n-1, 3^n-1) = 1 for infinitely many n (OEIS A263647). It is open and expected to be true. log_log_exponent needs one constant c that is both the limsup rate of loglog H(n)·loglog n/log n and an all-large-n upper bound, so it needs the sharp constant for the number of primes p with p-1 | n; open. For two_pow_upper I checked by hand that the ∀ε form is equivalent to: ∃C, eventually K(n) < exp(n^{C/loglog n}). Every odd prime q with q-1 | n must divide K(n), so K(n) ≥ ∏ of those primes, which is the lower-bound mechanism. My attempts at an upper bound (union bound, or forcing small-index primes q | 2^n-1 to divide k) only reach exp(n^{1+o(1)}), worse than the trivial 2^n-1. No proof. No formalization flaw found; the n = 0 conventions are handled in the file."
 },
 {
  "file": "ErdosProblems/854.lean",
  "open": [
   "erdos_854.parts.i",
   "erdos_854.parts.ii"
  ],
  "earlier": "no_progress, tractability 1: Part (i) is a value (Θ) question whose answer is a sorry placeholder; part (ii) asks whether |gapSet(n_k)| ≥ c·maxGap(n_k) for large k. Both are open (erdosproblems: open, one unadjudicated forum proof claim). The definitions are sound: 0 is not coprime to n_k for k ≥ 1, and gaps that wrap past n_k are correctly excluded.\nI checked these elementary facts:\n(a) gapSet(n_k) ⊆ gapSet(n_{k+1}) for k ≥ 1. Among the p_{k+1} ≥ 3 CRT lifts of a consecutive coprime pair, at most two lose an endpoint.\n(b) Every even t ≤ (2−o(1))k is a gap: make a odd and give each even interior position its own prime greater than t.\nA standard sieve construction should push (b) to ≫ k log k, but I did not check this in detail.\n(c) In a maximal gap G, every prime p ∤ G covers some interior position uniquely; otherwise p could be moved to lengthen the gap.\nOEIS A389839 and A048670 show that every even number up to the largest gap occurs, except near the top for k = 6 and k = 8. Even so, proving (ii) needs either a structural link between the number of distinct gaps and the Jacobsthal function, or a near-optimal Jacobsthal upper bound. Known bounds only place j(n_k) between about k log²k·logloglog k/loglog k (FGKMT) and k² log² k (Iwaniec). Single-prime modifications of a maximal gap give only O(k) new gap values."
 },
 {
  "file": "ErdosProblems/959.lean",
  "open": [
   "erdos_959"
  ],
  "claims": [
   "issue 5676 (closed, 2026-09-11, tadamcz): ErdosProblems/959: `erdos_959` replaces the estimate of `extremalGap n` with a limit-existence question [erdos_959] https://github.com/google-deepmind/formal-conjectures/issues/5676"
  ],
  "earlier": "no_progress, tractability 0: A value question whose answer is an opaque `sorry` definition, so the formal statement cannot be proved or refuted as written. The definitions are sound: multiplicityGap equals f(d1) - f(d2), ties give 0, and the findGreatest bound is valid. The exact order lies between the proved n^{1+c/log log n} and O(n^{4/3}), so it is tied to the open unit-distance problem."
 },
 {
  "file": "ErdosProblems/983.lean",
  "open": [
   "erdos_983.parts.ii"
  ],
  "earlier": "no_progress, tractability 1: parts.ii is a value question: find an asymptotic formula answer(k,n) for f(k,n), uniform over all k(n) with π(n)+1 < k(n) = o(n). `answer` is a sorry definition. The statement is trivially satisfiable by answer := f, which is the repository's standard tautology caveat and not a solution. Otherwise the formalization is faithful. k = o(n) forces k ≤ n eventually, so f is a genuine minimum. f ≥ 1 because some A omits 1. The `∀ᶠ` and `~` edge cases behave correctly. Known results cover only the endpoints: Erdős–Straus give f(π(n)+1,n) = 2π(√n) + o(√n/(log n)^A), and f(cn,n) = log log n + (c_1+o(1))√(2 log log n) for fixed 0<c<1. Part (i) was settled on the erdosproblems forum. No asymptotic for the intermediate range is known and I found no route to one. The tractability score reflects open-ended research. Next step suggested: Research-level: interpolate between the prime-graph regime (k near π(n)) and the Erdős–Kac regime (k ≍ n), for example by studying k = π(n) + m with m = n^θ."
 },
 {
  "file": "OEIS/218656.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: x <= n gives x < y = 2n+1-x, and the exception sets map 2n+1 to n correctly. All four statements are Bunyakovsky/Goldbach-type and open. conj_1 implies there are infinitely many primes x^4+y^4. conj_2 is equivalent to: every odd N >= 3 has a Gaussian prime a+bi with a, b > 0 and a+b = N; no known method gives this. My own Miller-Rabin search for n <= 3000 (compositeness verdicts are rigorous) found no failures for e = 2 or 4. It reproduced the exception sets exactly: {3,4,27,36,37,52} for x^8+y^8 and {2,4} for x^16+y^16. OEIS records Fiorentini's 2023 check for 2n+1 <= 10^6. I found no literature resolution. Next step suggested: None feasible. A counterexample beyond 10^6 is heuristically very unlikely, since the expected count grows like n/log n."
 },
 {
  "file": "OEIS/219791.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 0: conj_1 implies there are infinitely many primes m^2+1 (Landau's problem), so it is out of reach. conj_2 is about generalized Fermat primes (xy)^(2^k)+1 and is heuristically true but open. The formalization is faithful. For n <= 6000 the only failures of conj_1 are n = 1, 6, 16, 24, exactly the excluded set. OEIS records a check to 1e7. conj_2 is in the OEIS Open benchmark and is not resolved there. Next step suggested: None feasible.",
  "second": true
 },
 {
  "file": "OEIS/219838.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ],
  "earlier": "no_progress, tractability 0: conj_1 implies there are infinitely many primes m^2+m+1. conj_2 implies the twin prime conjecture. conj_3 for each prime p implies infinitely many prime values of Phi_p. All are open. Formalization check: (xy-1) truncation and division are harmless for xy >= 2. Note that p = 2 is included, which gives xy+1 prime; it has no local obstruction. My Miller-Rabin check for n <= 6000 gave: conj_1 fails only at n = 1; the twin variant's last failure is exactly 1157; the p = 5 and p = 7 last failures are 28 and 46, matching OEIS. The p = 2 case fails only at n in {1, 6, 30, 54}, so it holds for 54 < n <= 6000. Next step suggested: None feasible."
 },
 {
  "file": "OEIS/219842.lean",
  "open": [
   "conjecture",
   "conjecture.variants.exists",
   "conjecture.variants.twin",
   "conjecture.variants.general"
  ],
  "earlier": "no_progress, tractability 1: The main statement and the 'exists' variant are Goldbach-type and open (OEIS records a check to 1e8). The twin variant implies the twin prime conjecture. In the general variant, truncated 2xy-m gives 0, which is not prime, so it adds no spurious solutions, and no prime gives a congruence obstruction. In a sieve check for n <= 12000, the main statement has no failures. The twin variant's last failure is exactly 357. The general variant's last failures for m = 3, 5, 7, 9, 11 are exactly Sun's thresholds 5090, 222, 1785, 548, 603. Next step suggested: None feasible."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q10', files })
