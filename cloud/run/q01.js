export const meta = {
  name: 'math-swarm-q01',
  description: 'Open-problem queue, slice q01 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/854.lean",
  "open": [
   "erdos_854.parts.i",
   "erdos_854.parts.ii"
  ],
  "earlier": "no_progress, tractability 1: Part (i) is a value (Θ) question whose answer is a sorry placeholder; part (ii) asks whether |gapSet(n_k)| ≥ c·maxGap(n_k) for large k. Both are open (erdosproblems: open, one unadjudicated forum proof claim). The definitions are sound: 0 is not coprime to n_k for k ≥ 1, and gaps that wrap past n_k are correctly excluded.\nI checked these elementary facts:\n(a) gapSet(n_k) ⊆ gapSet(n_{k+1}) for k ≥ 1. Among the p_{k+1} ≥ 3 CRT lifts of a consecutive coprime pair, at most two lose an endpoint.\n(b) Every even t ≤ (2−o(1))k is a gap: make a odd and give each even interior position its own prime greater than t.\nA standard sieve construction should push (b) to ≫ k log k, but I did not check this in detail.\n(c) In a maximal gap G, every prime p ∤ G covers some interior position uniquely; otherwise p could be moved to lengthen the gap.\nOEIS A389839 and A048670 show that every even number up to the largest gap occurs, except near the top for k = 6 and k = 8. Even so, proving (ii) needs either a structural link between the number of distinct gaps and the Jacobsthal function, or a near-optimal Jacobsthal upper bound. Known bounds only place j(n_k) between about k log²k·logloglog k/loglog k (FGKMT) and k² log² k (Iwaniec). Single-prime modifications of a maximal gap give only O(k) new gap values."
 },
 {
  "file": "ErdosProblems/856.lean",
  "open": [
   "erdos_856"
  ],
  "earlier": "no_progress, tractability 1: This is a value question: f_k(N) = Θ(answer k), with answer a sorry placeholder. f is a genuine maximum, since A = ∅ is admissible and the candidate set is finite. The best known bounds are (log N)^{c_k − o(1)} ≤ f_k(N) ≪ log N/log log N (Tang–Zhang 2025; Erdős 1970). For k = 3 the upper bound is (log N)^{0.8898+o(1)}. The true order is unknown, so no explicit Θ answer can currently be proved. The erdosproblems database lists it as open with one unadjudicated proof claim."
 },
 {
  "file": "ErdosProblems/86.lean",
  "open": [
   "erdos_86"
  ],
  "earlier": "no_progress, tractability 0: The statement is a faithful formalization of Erdős's $100 C4-free hypercube conjecture. hypercube joins vertices that differ in exactly one coordinate, ⊑ means containment as a (not necessarily induced) subgraph, and ncard is finite here. Known bounds: C4-free subgraphs with (1/2)(n+√n)2^{n−1} edges exist (Brass–Harborth–Nienborg), so ε cannot be 0. The best upper bound is about 0.6068·n2^{n−1} (Baber 2012; Balogh–Hu–Lidický–Liu 2014), so the statement is open for ε < 0.1068. No progress."
 },
 {
  "file": "ErdosProblems/959.lean",
  "open": [
   "erdos_959"
  ],
  "claims": [
   "issue 5676 (closed, 2026-09-11, tadamcz): ErdosProblems/959: `erdos_959` replaces the estimate of `extremalGap n` with a limit-existence question [erdos_959]"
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
  "file": "OEIS/219023.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: none of the truncated subtractions bite for n >= 4. All four statements are stronger than Oppermann's conjecture and are open. In an exhaustive sieve check for n <= 15000, the last n with no witness is exactly 2732, 3512, 1828 and 4517 for conj_1 to conj_4. These are precisely the Lean thresholds. OEIS records conj_1 checked to 1.4e7. conj_1 is in Epoch's OEIS Open benchmark (arXiv:2608.11941) and is not listed as resolved there. Next step suggested: None feasible beyond extending the numerical verification."
 },
 {
  "file": "OEIS/219055.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 0: conj_1 implies Goldbach's conjecture for even n > 8012. conj_2 with d1 = d2 = 0 is Goldbach/Lemoine strength. Both are open. The formalization is faithful: p > q is encoded as (c+1)q < n, truncation gives 0, and the quantifier order is correct. The OEIS entry says since Aug 2026 that Adamczewski (arXiv:2608.11941) gives a 'proof' of 'the first conjecture'. That proof covers only the benchmark item oeis_219055_conjecture_1: 'if a(n) > 0 above the thresholds, then Goldbach, Lemoine and infinitely many prime pairs (p, p+6) hold'. It does not prove positivity itself, so do not mark this as solved. In a sieve check for n <= 1e5 the last failures are exactly 8012 (even) and 15727 (odd), and the test values match. Next step suggested: None. The write-up documents the status so the OEIS comment is not mistaken for a resolution."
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
 },
 {
  "file": "OEIS/219864.lean",
  "open": [
   "conjecture",
   "conjecture.variants.exists",
   "conjecture.variants.general",
   "conjecture.variants.one_and_seven",
   "conjecture.variants.even"
  ],
  "earlier": "no_progress, tractability 1: All five statements are open. The 'even' variant implies Goldbach for even n > 1558. The formalization is faithful. The hypothesis m mod 6 != 5 is exactly the mod-3 obstruction: for n divisible by 3, only p = 3 survives. Lean's Int emod handles negative m correctly (-1 % 6 = 5). Allowing negative Z-primes is irrelevant for large n. In a sieve check for n <= 12000: the main statement's last failure is 7, one_and_seven's is 4190 and even's is 1558, all matching. Sun's general thresholds for m = -3, 7, 9, -9, -11, 13, 15 also match. For m = 3, Sun's 'n > 1' needs q = 0 to be allowed; with the formal 0 < q, n = 2 and n = 5 fail. This does not affect the eventually-true statement, but matters if anyone adds an explicit-threshold variant. Next step suggested: None feasible.",
  "second": true
 },
 {
  "file": "OEIS/220272.lean",
  "open": [
   "conjecture",
   "conjecture.variants.exists",
   "conjecture.variants.le",
   "conjecture.variants.general",
   "conjecture.variants.two_mul_add_one"
  ],
  "earlier": "no_progress, tractability 1: All statements are open; OEIS records the main one checked to 3e9. The formalization is faithful, and the Z-prime of mxy+r with m, x, y >= 1 is just a positive prime. In a sieve check for n <= 1e5, the main and 'le' (x <= y) variants fail only at n <= 2. All 11 of Sun's (m, r) thresholds, including (2,1) at 488, are reproduced exactly as last failures. Next step suggested: None feasible."
 },
 {
  "file": "OEIS/223086.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 0: This is the orbit of 64 under Collatz's original permutation A006368, of the kind Conway called 'unsettleable'. Showing the orbit is infinite (never returns to 64) is open and of Collatz difficulty. The formal statement is correct: the file itself proves it equivalent to there being no k > 0 with step^[k] 64 = 64. Heuristically the orbit grows, since the mean log-growth per step is (1/2)log(9/8) > 0. No literature resolution. It is in the OEIS Open benchmark and not resolved there. Next step suggested: None."
 },
 {
  "file": "OEIS/234642.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "partial, tractability 1: The formalization is faithful: 0 < a n holds iff some x has phi(x)>0 and x % phi(x) = n, since x=0 is excluded and sInf of the empty set is 0. The conjecture is open; D. Johnson checked it for n <= 10^9 (OEIS). New rigorous unconditional partial result: #{n<=X : a(n)=0} << X/(log X)^A for every A, so the conjecture holds on a set of density 1. The proof uses two identities: pq mod phi(pq) = p+q-1 for distinct odd primes, and 2^a pq mod phi = 2^a(p+q-1) for a>=1 and distinct primes >=5. These cover odd n with n+1 a Goldbach number, and even n = 2^a m with m+1 a sum of distinct primes >=5. The almost-all binary Goldbach theorem (Chudakov–van der Corput–Estermann, mean-square form) then bounds the exceptional set. Conditional corollary: the whole conjecture follows if every even N>=16 is a sum of two distinct primes >=5. I checked that hypothesis for N <= 2*10^5, and handled the leftover cases by explicit families (p^{j+1}, 2^a p^{j+1}, 2^a 3^b p). All the identities were machine-checked. A full proof looks Goldbach-hard, because every x-family gives only binary or one-prime linear forms in free primes. Next step suggested: Optionally formalize Lemmas 1-2 and the conditional reduction in Lean. A full proof needs Goldbach-type input.",
  "second": true
 },
 {
  "file": "OEIS/234694.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5",
   "conjecture_6"
  ],
  "earlier": "no_progress, tractability 0: All six statements are faithful to Sun's definitions (nth Prime (j-1) = prime(j); prime(m) > m, so the natural-number subtraction is harmless). A computation in formal semantics for n <= 10^4 found no failures above the stated thresholds 9, 51, 9, 21, 483, 3. Each threshold is sharp: the largest failing n equals it. The test values a(2..5) = 1, 0, 2, 1 were reproduced. The statements are intractable. conjecture_6 implies the twin prime conjecture, since m = k + prime(n-k) >= n+1, so prime(m) is unbounded. The others imply that infinitely many primes have special forms such as prime(p)-p+1 prime. Next step suggested: None feasible: this is at least as hard as the twin prime conjecture.",
  "second": true
 },
 {
  "file": "OEIS/236566.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 0: Both statements are faithful: Nat.nth Nat.Prime (p+1) = prime(p+2), and range(2n) covers all primes p < 2n. conjecture_1 implies binary Goldbach; Sun verified it for n <= 2*10^8. conjecture_2 implies Lemoine's conjecture and the twin prime conjecture. Adamczewski's OEIS Open paper only proves this implication; it does not resolve the conjecture. A computation in formal semantics shows conjecture_2 holds for all 30 < n <= 10^6, failing only at n = 1, 2, 3, 15, 27, 30. Intractable. Next step suggested: None: this is Goldbach/Lemoine-hard."
 },
 {
  "file": "OEIS/236998.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ],
  "earlier": "no_progress, tractability 1: All three statements are faithful (Icc 1 ((n-1)/2) is exactly 0<k<n/2), and no flaw was found. I extended the verification but have no proof. conjecture_3: writing n = j + s(j)t^2, with s(j) the squarefree part of phi(j), I sieved all n <= 10^7. The only exceptions are 4, 7, 60, 199, 267, exactly Sun's list; brute force agrees for n <= 3000. conjecture_2 holds for 20 < n <= 10^5, failing only at 3, 4, 5, 6, 7, 10, 20. Its witness counts grow slowly: 14, 19, 24, 24 at n = 10^3, 10^4, 5*10^4, 10^5. For conjecture_1 (Sun verified it to 2*10^6), elementary families cover n with suitable divisors: n=3j with j odd, 6j with 5 not dividing j, 5j with j even, 9j, 10j with 3|j, and so on. Prime n is the hard additive case, with no route to a proof. Next step suggested: A proof for prime n needs new ideas. Further computation is unlikely to change anything."
 },
 {
  "file": "OEIS/237348.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 0: Both statements are faithful (k,m>0, so nth Prime(prime(m)-1) = prime(prime(m))). conjecture_1 implies de Polignac's conjecture for every d. If only finitely many primes p had p+2d prime, both index sets would be finite and so would their sumset. conjecture_2 contains d=1 with N=2, so it implies the twin prime conjecture. FFT convolution in formal semantics verifies conjecture_2 for every d = 1..10 and all N(d) < n <= 10^5, and each listed N(d) is sharp. Intractable. Next step suggested: None: this implies de Polignac's conjecture and the twin prime conjecture."
 },
 {
  "file": "OEIS/238585.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5"
  ]
 },
 {
  "file": "OEIS/238902.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful. 0 counts as a square (m.sqrt^2 = m) and as triangular (IsTriangular 0), which agrees with the OEIS data (a(1) = 1 needs pi(pi(1)) = 0 to count). Lean's (n+1)/2 is floor division, which matches 'k <= (n+1)/2' for integer k. Sun checked (i) up to 2*10^5 and (ii) up to 10^5 (OEIS). Heuristically the expected number of square hits grows only like log n, and there is no proof technique. Open. Next step suggested: None realistic.",
  "second": true
 },
 {
  "file": "OEIS/239957.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 0: A p is the existence of an integer k with k^2+1 < p and orderOf((k^2+1 : ZMod p)) = p-1. This faithfully encodes Sun's prize conjecture (RMB 2000): every prime has a primitive root of the form k^2+1 below p. It is open. Even for large p the problem is hard: k ranges only up to sqrt(p), just too short for Weil/Burgess-type character-sum bounds for the values k^2+1. So even a conditional or large-p proof does not follow directly. No formalization flaw (p = 2 and p = 3 are fine). Next step suggested: None realistic.",
  "second": true
 },
 {
  "file": "OEIS/240088.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 2: The Lean count is faithful: Nat.triangular i = i(i+1)/2 and polygonalNumber 5 k = 3k(k-1)/2 + k = k(3k-1)/2, with nonnegative indices; range(n+2) contains every needed index. The conjecture is that T_i + j^2 + P_k represents every n with i, j, k in N (Sun's 2009 Conjecture 1.1). The OEIS entry gives it only as a conjecture (Wilson: checked for n < 10^10). Sun's Sci. China Math. 2015 paper proves (p3, 4p4, p5) universal, but only with x, y, z in Z, i.e. with generalized pentagonal numbers, which does not give the N statement. In quadratic-form terms: 24n+4 = 3u^2 + 24y^2 + w^2 with u odd and |w| = 5 mod 6 or |w| = 1. The condition on |w| is not a congruence on w (it depends on the sign), which is what makes the N version hard. Literature check limited: the web search budget was used up, so only the OEIS and arXiv pages were read. Next step suggested: Search the literature after 2016 (Sun; Ju-Oh; Kane-Liu and others) for a proof of N-universality of (p3,p4,p5). This was not possible here because the WebSearch budget was used up.",
  "second": true
 },
 {
  "file": "OEIS/2407.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 0: A p means p is prime and p + k^3 = (k+1)^3 for some k > 0, i.e. p = 3k^2+3k+1. The formal statement is the infinitude of primes of this quadratic form, a Bunyakovsky/Landau-type problem that is open (no quadratic polynomial is known to take infinitely many prime values). The formalization is faithful. Next step suggested: None.",
  "second": true
 },
 {
  "file": "OEIS/242174.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "second": true
 },
 {
  "file": "OEIS/2426.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "partial, tractability 1: The (->) half of the iff is proved: for every prime p >= 5, T_p = 1 (mod p^2). This direction is NOT new (Sun says in OEIS A002426 that he proved it); the write-up gives a complete, elementary proof written for formalization. Sketch: C(p,2k) = -p(2k)^{-1} mod p^2, which reduces the claim to S = sum_{k<=h} C(2k,k)/k = 0 mod p, h = (p-1)/2. Then C(2k,k) = (-4)^k C(h,k) mod p and the identity sum C(h,k)x^k/k = sum_j ((1+x)^j-1)/j give S = sum_j ((-3)^j-1)/j mod p. Both sums equal (2 - G(y))/p with G(y^2) = (1+y)^p + (1-y)^p, and G(-3) = 2^p = G(1) because 1 +- sqrt(-3) = 2e^{+-i pi/3} and p = +-1 mod 6. Checked by computation for 5 <= p <= 2500. Also checked that the iff holds for 4 <= n <= 4000. The open part is (<-): no composite n > 3 with T_n = 1 mod n^2 (Sun checked to 8*10^5). It is a no-pseudoprime statement and not tractable. No formalization flaw. Next step suggested: Formalize the prime direction in Lean following Steps 1-6 of the write-up. The converse is open.",
  "second": true
 },
 {
  "file": "OEIS/242775.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful (concatThrees k p = ((10^k-1)/3)*10^D + p, and sInf of the empty set is 0). A disproof would need a covering-congruence argument. New rigorous obstruction: for a prime q other than 2, 3, 5 and p, ord_q(10) | k implies N_k = p (mod q). So the class k = 0 of any finite covering can only be covered by p itself, and any covering counterexample p must divide 10^L - 1. Standard algebraic factorizations cannot cover that class either, since they would factor N_0 = p. My first attempted construction (p = (10^D - m^2)/3 with covering set {37,13,31,41,271,241,2161}) fails for exactly this reason. With complete factorizations of Phi_e(10), e | L, no prime p >= 7 admits a prime-covering of any period L dividing 72, 120 or 144 (each candidate leaves at least 3 to 34 residues uncovered). Partial lists for L = 180 and 240 also fail. Heuristics say coverings get less likely as L grows. The conjecture itself is unprovable by current methods. Next step suggested: Optional: complete the factor lists for L = 180, 240, 360 and run the prepared PRP search (prp242775.py) for primes p | 10^L - 1. It was not run because the machine was overloaded.",
  "second": true
 },
 {
  "file": "OEIS/243512.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: mkRat normalizes, and a n != 0 iff some i > 0 has abundancyDiff i = n. Equivalently, abundancyDiff(i) is the reduced numerator of s(i)/i = (sigma(i)-i)/i. Families: i = q^2 gives q+1; i = pq gives p+q+1 (Goldbach-like); i = 6q gives q+2; i = p*q with q = p(n-1)-1 prime gives n. More generally i = mq with q = -1 mod den(sigma(m)/m) gives (A-B)(q+1)/B + 1. Every route reduces to Dickson/Schinzel-type existence of prime pairs, and no unconditional construction was found. The OEIS b-file (n <= 629) has no zeros. Open. Next step suggested: None realistic.",
  "second": true
 },
 {
  "file": "OEIS/262813.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "earlier": "no_progress, tractability 1: Both formal statements match Sun's conjecture on A262813: every n>0 is x^3+y^2+T(z) with z>0, and a(n)=1 exactly for n in {1,9,21,35,98,152,306}. The summation ranges [0,n],[0,n],[1,n] catch every representation, since x<=x^3, y<=y^2 and z<=T(z). The iff in conjecture_2 is the intended reading, and the OEIS data confirm a(n)=1 at all seven listed values. Mauro Fiorentini verified the conjecture to 10^11 (OEIS, 2023). This is a ternary additive problem with a cube plus a density-zero binary form, beyond current methods. No flaw found, no resolution in the OEIS entry (revised May 2026). Web search was unavailable (budget exhausted), so the status check rests on the OEIS entry. Next step suggested: None feasible short of new methods for ternary problems with a cube.",
  "second": true
 },
 {
  "file": "OEIS/262824.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3",
   "conjecture_4",
   "conjecture_5"
  ],
  "earlier": "no_progress, tractability 1: All five formal statements are faithful transcriptions of the A262824 comments: part (i) for m=3,4,5,6, and part (ii) for w^2+x^3+2y^3+z^4, w^2+x^3+2y^3+3z^4, w^2+x^3+2y^3+6z^4 and 2w^2+x^3+4y^3+z^4. Fiorentini verified (i) and (ii) up to 10^11 (OEIS, Jul 2023), so a computer search will not find a small counterexample. Proving that every n is a square plus three weighted cubes (or two cubes and a fourth power) is far beyond current circle-method technology. Web search was unavailable, so the status check rests on the OEIS entry. Next step suggested: None feasible.",
  "second": true
 },
 {
  "file": "OEIS/262880.lean",
  "open": [
   "conjecture_1",
   "conjecture_2"
  ],
  "second": true
 },
 {
  "file": "OEIS/265100.lean",
  "open": [
   "vantieghem_conjecture"
  ],
  "earlier": "no_progress, tractability 0: Vantieghem's conjecture: C(2^n-1) = 0 mod 3 for all n>8. By the (proved) Conjecture 5, C(m) = 0 mod 3 iff m and m+1 both have a base-3 digit 2. Since 3 does not divide 2^n, the last base-3 digit of 2^n is 1 or 2, so subtracting 1 changes only that digit and it does not become 2. So the statement is equivalent to: for every n>8, 2^n has a base-3 digit 2 in some position >= 1. That is a strengthening of Erdős's ternary-digit conjecture for powers of 2, a famous open problem. I checked numerically that it holds for 8<n<=6000: the Kummer carry test agrees with the digit criterion. I also confirmed C(255) = 2 mod 3, so the docstring's sharpness claim is right. No flaw found. Next step suggested: None; it implies Erdős's ternary conjecture."
 },
 {
  "file": "OEIS/268755.lean",
  "open": [
   "consecutive_pairs"
  ]
 },
 {
  "file": "OEIS/276457.lean",
  "open": [
   "every_natural_occurs"
  ]
 },
 {
  "file": "OEIS/280831.lean",
  "open": [
   "conjecture"
  ],
  "earlier": "no_progress, tractability 1: Sun's 1680-conjecture (prize 1680 RMB). The formal predicate allows y=0 or z=0, in which case x^4 is trivially a square. So by Legendre's three-square theorem, plus the scaling (x,y,z,w) -> 2(x,y,z,w), the statement reduces to n = 8k+7 with positive x,y,z,w. Sun states exactly this equivalence in the OEIS entry, so this is intended, not a flaw. Qing-Hu Hou verified it to 10^8, and the OEIS entry (revised May 2026) still lists it as open. Web search was unavailable, so the status check rests on the OEIS entry. Next step suggested: None feasible."
 },
 {
  "file": "OEIS/280864.lean",
  "open": [
   "conjecture"
  ],
  "claims": [
   "issue 7192 (closed, 2026-10-12, derekste): Formalize the A280864 cup-of-coffee permutation conjecture [conjecture]"
  ],
  "earlier": "no_progress, tractability 2: The formal statement is equivalent to the OEIS conjecture. The required primes (in a(n-1) but not a(n-2)) and forbidden primes (in both) are disjoint, so infinitely many eligible candidates always exist. Hence FollowsRule has exactly one solution, the greedy sequence, and the greedy sequence is the lexicographically earliest infinite valid sequence. The conjecture is that this sequence is surjective onto the positive integers. Sloane's Properties file proves every prime and every even number appears, and that the sequence is a permutation iff it contains every odd square. Equivalent sufficient conditions are infinitely many Type II primes, or infinitely many powers of 2 preceded by even terms. I re-derived constraints on a hypothetical smallest missing m: m is an odd composite, all large primes would be Type I, and every late satisfied term would share a prime with m. That gave no contradiction. The OEIS entry (revised Dec 15 2026) still lists it as open. Next step suggested: Prove infinitely many Type II primes, or infinitely many powers of 2 preceded by an even term; either gives the result by Sloane's reduction."
 },
 {
  "file": "Wikipedia/JugglerConjecture.lean",
  "open": [
   "juggler_conjecture"
  ],
  "earlier": "no_progress, tractability 0: The formal statement is faithful. jugglerStep n = floor(sqrt n) for even n and floor(n^(3/2)) for odd n, using exact real rpow with real exponents 1/2 and 3/2 (not truncated natural-number division). 1 is a fixed point, so m = 0 works for n = 1. The juggler conjecture is open: it is verified computationally to large bounds but has no proof. I found no flaw and no claimed resolution, including in my scan of the OpenAI catalogue. Next step suggested: None feasible; any proof would need new dynamics/number-theory ideas.",
  "second": true
 },
 {
  "file": "Wikipedia/Kakeya.lean",
  "open": [
   "kakeya_set_conjecture"
  ],
  "claims": [
   "issue 6910 (open, 2026-10-07, mo271): Wikipedia/Kakeya: the Kakeya set conjecture holds in dimension 4 [kakeya_set_conjecture]"
  ],
  "earlier": "solved_in_literature, tractability 6: This is a claimed resolution with a Lean formalization, not checked by me and not peer reviewed. OpenAI's preprint 'Local smoothing for the Euclidean wave equation' (dated Oct 25, 2026, openai/math) claims Sogge's local smoothing in every dimension n >= 2, and from it the Kakeya maximal and dimension conjectures. Its Lean comparator challenge (lean/ComparatorChallenges/LocalSmoothing.lean; config LocalSmoothing.json, permitted axioms propext, Quot.sound and Classical.choice only) contains the target theorem kakeya: for all n >= 2 and all F in EuclideanSpace R (Fin n) with IsKakeyaSet F, dimH F = n. IsKakeyaSet means a unit segment {x + t w : t in [-1/2, 1/2]} in every unit direction, with no measurability assumed. That is the formal-conjectures statement: put x = a + w/2 to turn affineSegment a (a+w) into OpenAI's segment, and the file's proved kakeya_1d covers n = 1. An uncompiled ~20-line Lean adapter draft is attached. The solution wrapper proves kakeya by exact OAI.MeasureTheory.Kakeya.kakeya and contains no sorry or axiom; I did not inspect the rest of the development. Upstream formal-conjectures (Dec 23) still says research open and does not cite this October release, although it marks other OpenAI results solved when OpenAI has a Lean proof (Falconer, Catalan, Kaplansky). Uncertain: no independent comparator or kernel replay that I could find, no refereeing, and OpenAI withdrew or repaired other manuscripts in Oct 2026. The web-sea Next step suggested: Build OpenAI's development, run the comparator with LocalSmoothing.json, then compile the adapter (KakeyaFromOAI.lean). If it all passes, mark kakeya_set_conjecture research solved with a formal_proof link. Also check BochnerRieszConjecture.lean and FourierRestrictionConjecture.lean against the same release."
 },
 {
  "file": "Wikipedia/KummerVandiver.lean",
  "open": [
   "kummer_vandiver"
  ],
  "earlier": "no_progress, tractability 0: The formal statement is faithful. For prime p : N+, p does not divide the class number of maximalRealSubfield (CyclotomicField p Q), which is Q(zeta_p)^+. Edge cases are fine: for p = 2 and 3 the real subfield is Q and the class number is 1. This is the Kummer-Vandiver conjecture, verified for p < 2^31 (Hart-Harvey-Ong) and open in general; heuristics even suggest rare counterexamples. I found no claimed resolution, including in the OpenAI catalogue scan. Next step suggested: None feasible; a counterexample search beyond 2^31 would be far over budget and is not expected to succeed.",
  "second": true
 },
 {
  "file": "Wikipedia/LanderParkinAndSelfridgeConjecture.lean",
  "open": [
   "lander_parkin_selfridge",
   "lander_parkin_selfridge.variants.five_three"
  ],
  "earlier": "no_progress, tractability 0: Both statements are faithful. Main statement: for n, m >= 1, positive x_i, y_j with x_i != y_j and equal sums of k-th powers, k <= n+m. For k = 0 the sums force n = m, so the conclusion is trivial; it is trivial for k <= 2 and follows from Fermat-type results for k = 3, 4. Repeated terms are allowed, matching the Wikipedia statement, and give no cheap counterexample: e.g. 2a^5 + b^5 = c^5 and a^5 + b^5 = 2c^5 are excluded by Darmon-Merel together with x_i != y_j. Every known equal-sums-of-like-powers identity satisfies n+m >= k. The conjecture is open from k = 5, where the (1,3) and (2,2) cases are unknown. The five_three variant (no x1^5 + x2^5 + x3^5 = y^5) is a famous open case that has been searched to very large bounds. I found no claimed resolution. Next step suggested: None feasible.",
  "second": true
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q01', files })
