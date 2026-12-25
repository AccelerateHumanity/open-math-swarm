export const meta = {
  name: 'math-swarm-q06',
  description: 'Open-problem queue, slice q06 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "OEIS/214497.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/21_27.lean",
  "open": [
   "kourovka_21_27"
  ],
  "earlier": "no_progress, tractability 1: The formal statement is faithful. The non-commutativity hypothesis excludes cyclic groups of prime order (C_2 is the only real exception). Faithfulness plus pretransitivity force Ω to be nonempty with |Ω| ≥ 2, so no vacuity. Status: open. Larsen–Shalev–Tiep prove it for sufficiently large simple transitive groups and for all alternating groups. Burness–Fusari prove it for primitive actions with soluble point stabilisers and check sporadic groups. A block system argument reduces it to primitive actions: a derangement on the blocks is a derangement on Ω. Groups of Lie type of non-large order with insoluble stabilisers remain open. Next step suggested: Make LST's 'sufficiently large' effective, then check the remaining small groups of Lie type with insoluble maximal subgroups by character theory, using structure constants on derangement classes."
 },
 {
  "file": "OEIS/216265.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/217317.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/217703.lean",
  "open": [
   "conjecture_1"
  ],
  "claims": [
   "pull request 8531 (open, 2026-11-28, nan0techn0): Link Lean disproof of the A217703 sign conjecture https://github.com/google-deepmind/formal-conjectures/pull/8531",
   "pull request 11358 (closed, 2026-12-22, umpolungfish): feat(millennium): formalise Yang-Mills existence and mass gap (Wightman formulation) https://github.com/google-deepmind/formal-conjectures/pull/11358"
  ],
  "second": true
 },
 {
  "file": "OEIS/229969.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3a",
   "conjecture_3b",
   "conjecture_4",
   "conjecture_5a",
   "conjecture_5b"
  ],
  "second": true
 },
 {
  "file": "OEIS/230241.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/230507.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "second": true
 },
 {
  "file": "OEIS/230718.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/232174.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/232194.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5",
   "conjecture_6"
  ],
  "second": true
 },
 {
  "file": "OEIS/233864.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "second": true
 },
 {
  "file": "OEIS/237578.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ],
  "second": true
 },
 {
  "file": "OEIS/237720.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ],
  "second": true
 },
 {
  "file": "OEIS/238568.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5"
  ],
  "second": true
 },
 {
  "file": "OEIS/24356.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/247824.lean",
  "open": [
   "conjecture_1"
  ],
  "second": true
 },
 {
  "file": "OEIS/253187.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "second": true
 },
 {
  "file": "Kourovka/21_89.lean",
  "open": [
   "kourovka_21_89"
  ],
  "earlier": "no_progress, tractability 1: The formal statement is faithful: Nat.partitionNumber n = Fintype.card (Nat.Partition n) = p(n), and the statement is '∀ n > 39, ¬ p(n) ∣ n!'. Status: open. The OEIS A046668 entry (MacHale) lists the solutions 1..39 and reports that the next term, if any, exceeds 2,000,000 (Kotesovec 2018), so I did not repeat the computation. A proof would need p(n) to have a prime-power factor not dividing n! for every n > 39, a Zsigmondy-type statement for p(n) far beyond current methods. Heuristically, the Dickman ρ(u) with u ≈ c√n/log n is summable, so finitely many solutions are expected. Next step suggested: None. A counterexample search beyond 2×10^6 has negligible expected value."
 },
 {
  "file": "OEIS/261307.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/34694.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/5_56a.lean",
  "open": [
   "kourovka_5_56a"
  ],
  "earlier": "partial, tractability 1: The formal statement is faithful; for p = 2, 3, K' is always abelian, hence p > 3. New partial result with a complete proof: for p ≥ 5, every finite group G of exponent p and class c with 2c ≤ p-1 embeds in K' for some finite K of exponent p and class ≤ 2c. Proof: let L = log G under Lazard and write L = S/R with S free on y_j. Map y_j to [a, b_j] in the free Lie algebra on a, b_1..b_d. By Lazard elimination, the [a, b_j] are free generators of the ideal J generated by the b's, and ad(a) raises a weight grading. Hence the ideal generated by R meets the image of S only in R, even modulo γ_{2c+1}. So L embeds in [M,M] for M = F/(I + γ_{2c+1}), of class ≤ 2c < p, and Lazard gives K = exp(M). Also shown: any such K must have class ≥ 2c, so the method is sharp, and groups of class > (p-1)/2 (which exist, e.g. R(2,5) of class 12) remain open. I checked every step by hand. Numerical check: 41 random and fixed cases over F_5 and F_7 gave injective images, and a deliberately bad embedding collapsed as expected. Novelty uncertain: possibly folklore, and no source was found. Next step suggested: Groups of exponent p with class between (p+1)/2 and p-1: K must then have class ≥ p, so a non-Lazard construction is needed, for example from relatively free (restricted Burnside) groups. A test case is p = 5, class 3."
 },
 {
  "file": "OEIS/37274.lean",
  "open": [
   "home_prime_conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/41.lean",
  "open": [
   "noPowerPartitionNumber"
  ],
  "claims": [
   "pull request 1641 (closed, 2026-01-13, rwst): OEIS A000041 https://github.com/google-deepmind/formal-conjectures/pull/1641"
  ],
  "second": true
 },
 {
  "file": "OEIS/5258.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/55487.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 5694 (closed, 2026-09-11, tadamcz): OEIS/55487: `conjecture` assumes `(p n).Prime` rather than asserting the required prime exists [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/5694"
  ],
  "second": true
 },
 {
  "file": "OEIS/67720.lean",
  "open": [
   "prime_add_one_of_a"
  ],
  "second": true
 },
 {
  "file": "OEIS/67836.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/69923.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/70518.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 10562 (open, 2026-12-15, digvijay2003): OEIS: open value conjectures return 0 or a 0 via sInf ∅ instead of Option ℕ [conjecture] https://github.com/google-deepmind/formal-conjectures/issues/10562"
  ],
  "second": true
 },
 {
  "file": "Kourovka/7_55.lean",
  "open": [
   "kourovka_7_55"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. 'Almost abelian' is an abelian K <= A with K.relIndex A != 0, i.e. finite index in A. 'Almost soluble' is a finite-index soluble subgroup. 'G = AB' is stated elementwise. Finite G is trivially fine, so the content is about infinite G. The problem is open: Kourovka v52 leaves it unmarked, and Amberg-Sysak (arXiv:1611.10093) call the general question open. A positive answer is known for linear groups (Sysak 1986), for residually finite groups (J. Wilson 1990), and when both factors are central-by-finite (N. S. Chernikov). I found no route to the general case."
 },
 {
  "file": "OEIS/71532.lean",
  "open": [
   "conjecture2",
   "conjecture3",
   "conjecture3_value"
  ],
  "claims": [
   "issue 8196 (open, 2026-11-23, LucaFrancoAtlas): OEIS A071532: numerical check suggests conjectures 2, 3 and 3_value are unlikely to hold [conjecture2, conjecture3, conjecture3_value] https://github.com/google-deepmind/formal-conjectures/issues/8196",
   "pull request 8555 (open, 2026-11-28, frido22): Show why the two proposed growth bounds for A071532 cannot both hold https://github.com/google-deepmind/formal-conjectures/pull/8555",
   "pull request 11358 (closed, 2026-12-22, umpolungfish): feat(millennium): formalise Yang-Mills existence and mass gap (Wightman formulation) https://github.com/google-deepmind/formal-conjectures/pull/11358"
  ],
  "second": true
 },
 {
  "file": "Kourovka/8_8.lean",
  "open": [
   "kourovka_8_8b"
  ],
  "claims": [
   "pull request 5857 (closed, 2026-09-12, homeowmorphism): feat(Kourovka): formalize Problem 8.8 b) (finitely presented group with every element conjugate to a power of a) https://github.com/google-deepmind/formal-conjectures/pull/5857"
  ],
  "earlier": "no_progress, tractability 1: Only kourovka_8_8b is open, and it is faithful: non-cyclic, Group.IsFinitelyPresented, and every g conjugate to a^n for some integer n. Finite examples are impossible. By Jordan's lemma, a finite group is never the union of the conjugates of a proper subgroup, so <a> = G and G would be cyclic. Any example is therefore infinite. Natural small candidates fail, for example the infinite dihedral group and BS(1,2): conjugation preserves the image in the abelianization, which cannot be matched. The finitely generated version (8.8a) was solved by Guba (1986), and Osin's two-conjugacy-class groups are not finitely presented. Part b) is not marked solved in Kourovka v52."
 },
 {
  "file": "OEIS/72200.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/1039.lean",
  "open": [
   "erdos_1039"
  ],
  "earlier": "solved_in_literature, tractability 9: Solved positively: erdos_1039 holds with c = log 2. Geng and Qiu (arXiv:2609.06461, Corollary 2.4) prove that some zero z_j satisfies B(z_j, 2^{1/n} - 1) inside {|p| < 1}. Earlier proofs are in forum posts by Price, Sothanaphan and Bloom, and Kitamura has a Lean formalization. I re-derived and checked every step:\n(A) prod_{i,j} |1 - a conj(u_i) u_j| <= (1 - a^n)^n on the torus, via a*L'(a) = n^2 - sum 1/(1 - a conj(u_i) u_j) and an H^2 Cauchy-Schwarz bound with the Blaschke function H = 1 - conj(B(0)) B.\n(B) prod_{i<j} (|u_i - u_j|^2 + 4 sinh^2 g) <= (sinh(ng)/sinh g)^n on the polydisk, via an explicit algebraic identity and the maximum modulus principle.\n(C) prod_i |p(w_i)| <= ((1+t)^n - 1)^n when |w_i - z_i| <= t, using the pairing identity and Cauchy-Schwarz with A = 1 + t.\n(D) The corollary follows by contradiction.\nThe formal rho is a genuine supremum: the set contains every r <= 0, and it is bounded above by 2 because {|p| < 1} lies in ball(0,2). Since 2^{1/n} - 1 >= (log 2)/n, the statement holds for all n >= 1. FC PR #8424 notes the claimed solution. Next step suggested: Update FC to solved, or formalize the proof. The hardest Lean step is the inequality sum_{i,j} 1/(1 - a conj(u_i) u_j) >= n^2/(1 - a^n), proved via H^2 and Blaschke products."
 },
 {
  "file": "OEIS/78680.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/78729.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/7918.lean",
  "open": [
   "conjecture1",
   "conjecture2"
  ],
  "second": true
 },
 {
  "file": "OEIS/81091.lean",
  "open": [
   "conjectureA81091"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/111.lean",
  "open": [
   "erdos_111.variants.one_add_eps"
  ],
  "earlier": "no_progress, tractability 2: The only open statement is erdos_111.variants.one_add_eps: one graph G with χ = ℵ_1 and h_G(n) = O(n^{1+ε}) for every ε > 0. The formalization is faithful: maxSubgraphEdgeDistToBipartite is a sup of a bounded nonempty set, equal to the induced-subgraph h_G. The per-ε version is solved (Clary 2026, via (2k−1)n^{1+1/k} for shift graphs Sh_k). The single-graph version is open, and the obvious constructions fail. h_G is monotone under subgraphs, so a disjoint union of the per-ε graphs inherits the worst exponent (Sh_1 is complete). A graph embedding in Sh_k for every k would have no odd cycles. The answer may hinge on deep, possibly set-theoretic, structure of finite subgraphs of ℵ_1-chromatic graphs (cf. Komjáth–Shelah, math/0212064). Next step suggested: Look for a 'diagonal' ℵ_1-chromatic graph whose n-vertex subgraphs embed in Sh_{k(n)} up to O(n) edges with k(n) → ∞, or a lower bound h_G(n) ≥ n^{1+δ} valid for all ℵ_1-chromatic G."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q06', files })
