export const meta = {
  name: 'math-swarm-q05',
  description: 'Open-problem queue, slice q05 (40 problem files)',
  phases: [{ title: 'Triage' }, { title: 'Solve' }, { title: 'Review' }, { title: 'Referee' }],
}
const A = args || {}
const root = A.root || '/home/user/open-math-swarm'
const files = [
 {
  "file": "ErdosProblems/445.lean",
  "open": [
   "erdos_445"
  ],
  "second": true
 },
 {
  "file": "Mathoverflow/518307.lean",
  "open": [
   "trinomialClosure_is_real_algebraic"
  ],
  "earlier": "no_progress, tractability 2: The formalization is faithful. realSolvable is the set of algebraic reals whose minimal polynomial has solvable Galois group. IsTrinomialClosed covers n ≥ 2. The closure is the sInf of subfields. The direction 'in the closure implies algebraic' is trivial, since the real algebraic numbers form such a subfield. MathOverflow 518307 has no answers, and the question is open. Standard facts, not new: M is closed under real square roots and n-th roots, and contains every real root of every polynomial of degree ≤ 4 over M. For cubics, the depressed cubic is a trinomial. For quartics, use Ferrari with a real resolvent root y0 > p/2. The asker shows that quintics with exactly one real root are handled. For 3 or 5 real roots, the trace-zero quadric has signature (3,1) or (4,0) and contains no real lines, so the Bring–Jerrard route fails. A single trinomial step of degree n into a totally real degree-m field needs n ≥ 2m, because a real trinomial has at most 3 real roots. The general case is research-level."
 },
 {
  "file": "WrittenOnTheWallII/GraphConjecture177.lean",
  "open": [
   "conjecture177"
  ],
  "earlier": "partial, tractability 3: Open; DeLaViña–Waller (2008) state that 'Conjecture 177 remains open'. The register notes an unreviewed proof from 20 Nov 2026. Checked exactly on all connected graphs with n ≤ 9: no violation, 854 equality cases at n = 9. 50 named graphs and annealing on n = 10–16 found nothing. From DLW Thms 3–5, it holds when σ ≤ 1, when 2α+σ ≤ n+1, or when 2α+σ ≤ n+⌈μ/2⌉. A counterexample needs σ ≥ 2 and 2α+σ > n + max(1, ⌈μ/2⌉). Many tight families exist (stars, K_{2,b}, complete multipartite, clique-plus-subsets), so any proof must be exact. Next step suggested: Refine the DLW Theorem 3 construction (maximum independent set A, components of V∖A) to make σ−1 more vertices of A leaves."
 },
 {
  "file": "ErdosProblems/49.lean",
  "open": [
   "erdos_49.variants.primes_maximal"
  ],
  "claims": [
   "issue 6291 (closed, 2026-09-19, Konamiu): Erdős Problem 49 https://github.com/google-deepmind/formal-conjectures/issues/6291",
   "pull request 6603 (closed, 2026-09-25, AItoBit): feat(ErdosProblems/49): formalise Erdős Problem 49 https://github.com/google-deepmind/formal-conjectures/pull/6603",
   "pull request 6596 (closed, 2026-09-25, AItoBit): feat(ErdosProblems/49): formalise Erdős Problem 49 https://github.com/google-deepmind/formal-conjectures/pull/6596",
   "pull request 6598 (closed, 2026-09-25, AItoBit): feat(ErdosProblems/49): formalise Erdős Problem 49 https://github.com/google-deepmind/formal-conjectures/pull/6598"
  ],
  "second": true
 },
 {
  "file": "ErdosProblems/50.lean",
  "open": [
   "erdos_50"
  ],
  "claims": [
   "issue 270 (closed, 2025-06-30, mo271): Erdős Problem 50: Differentiability of the phi(n)/n distribution https://github.com/google-deepmind/formal-conjectures/issues/270",
   "issue 5656 (closed, 2026-09-11, tadamcz): ErdosProblems/50: `erdos_50_singular` demands singularity on all of ℝ though `f` is fixed only on [0,1] https://github.com/google-deepmind/formal-conjectures/issues/5656"
  ],
  "second": true
 },
 {
  "file": "WrittenOnTheWallII/GraphConjecture183.lean",
  "open": [
   "conjecture183"
  ],
  "earlier": "solved_in_literature, tractability 6: Proved in B. Ardıç's preprint (Zenodo, 30 Nov 2026; AI-assisted, not refereed), which the Lean file also cites. The reduction is: right side ≤ n+1 except when rad r is odd ≥ 3 and Δ(G²) = n+1−r. Outside that case DLW Thm 4 applies. For r ≥ 5, a pendant path plus the rooted DLW lemma suffices. For r = 3, tight graphs are claw-free with an odd hole of length β+1, and a case analysis of attachments (3-runs, hubs, 2+2) forces a vertex of eccentricity ≤ 2. I re-verified Sections 2–6 line by line. I also give a shorter end for Part III: every hole vertex has eccentricity ≤ 2 once 2+2 vertices exist on all separated hole-edge pairs (see the 182 write-up). The formal statement matches. Computations: no violation for n ≤ 9; annealing on n = 10–16 found nothing; 216 equality cases at n = 9. Next step suggested: Independent referee check. The companion WOWII183.lean still has 12 sorries; completing it would give a formal proof."
 },
 {
  "file": "Kourovka/12_19.lean",
  "open": [
   "kourovka_12_19"
  ],
  "earlier": "no_progress, tractability 1: The formal statement matches the Notebook. Maps act on the right, so alpha-phi = psi means psi = phi composed with alpha, which is `φ.comp α`. The latest Notebook (arXiv:1401.0300v52, 14 Dec 2026) still lists 12.19 as open, and searches found no resolution. One observation, not a theorem. By Nielsen's theorem applied to the first coordinates, every generating 2n-tuple of F_n x F_n is Nielsen-equivalent to ((x_1,a_1),...,(x_n,a_n),(1,c_1),...,(1,c_n)). Such a tuple generates exactly when c normally generates F_n (with <a,c> = F_n). When a is a basis, every Andrews-Curtis move on c can be done by Nielsen moves. So the question is closely tied to the Andrews-Curtis conjecture, and potential AC counterexamples such as Akbulut-Kirby AK(3) give candidate counterexamples. I did not prove an implication in either direction: reducing a general a to a basis is the missing step. Next step suggested: Try to prove that every tuple ((x_i,a_i),(1,c_j)) is Nielsen-equivalent to one with a = (y_1..y_n). Then the AC conjecture would imply 12.19. Separately, look for a Nielsen invariant separating ((x_i,y_i),(1,c_j)) for c = AK(3) from the standard tuple."
 },
 {
  "file": "ErdosProblems/679.lean",
  "open": [
   "erdos_679.parts.i"
  ],
  "claims": [
   "issue 873 (open, 2025-10-07, mo271): Erdős Problem 679 https://github.com/google-deepmind/formal-conjectures/issues/873"
  ],
  "second": true
 },
 {
  "file": "Kourovka/12_4.lean",
  "open": [
   "kourovka_12_4.parts.i",
   "kourovka_12_4.parts.ii"
  ],
  "earlier": "no_progress, tractability 1: Both parts are faithful to the Notebook. Mathlib's commutator differs from the Notebook's only by inverting x and y, which does not matter under the universal hypothesis. Part (i) asks whether G' has finite exponent, and part (ii) whether G is soluble. Notebook v52 still lists both as open, with only the 1967 Gupta-Mendelsohn result that G' is a 3-group. If G' had exponent 3 it would be nilpotent, since groups of exponent 3 are nilpotent of class at most 3, and (ii) would follow. So the real difficulty is (i). No progress. Next step suggested: Study the relatively free groups of the variety [x,y]^3 = 1 on 2 or 3 generators, starting with nilpotent quotient computations of G'."
 },
 {
  "file": "ErdosProblems/726.lean",
  "open": [
   "erdos_726"
  ],
  "second": true
 },
 {
  "file": "Kourovka/13_57a.lean",
  "open": [
   "kourovka_13_57a"
  ],
  "earlier": "no_progress, tractability 2: The formal statement is faithful. I read Mazurov-Nedorezov (1996) directly: they prove the p = 2 case and say explicitly that p = 3 remains open, and v52 still lists 13.57a as open. Their example for p > 3: G = S_p V_0, where V_0 is the augmentation submodule of the F_p permutation module, and phi is conjugation by pi v_1 with pi a p-cycle. It works because a p-cycle is self-centralizing and acts on V_0 as one Jordan block of size p-1. My own observations, routine or heuristic only: the property passes to phi-invariant subgroups and to quotients by phi-invariant normal 3'-subgroups. C_{G/Z(G)}(phi) is an elementary abelian 3-group. A minimal counterexample has G/R simple (R the soluble radical), O_{3'}(G) = 1, and Z(G) a 3-group. For p = 3 the MN-type construction S x| V_0 with phi = conjugation by pi*w forces every conjugate of pi to act quadratically on V_0/C_{V_0}(S), and needs dim H^1 >= dim C(pi). I checked by hand that this fails for S = A_5, PSL(2,7) and C_3 x T, and argued it fails for the vector-space case where phi acts trivially on T. None of this decides the question. Next step suggested: Classify simple T with an automorphism or element of order 3 whose centralizer is a 3-group (via Feit-Thompson for self-centralizing C_3, then CFSG). Then analyse 3-group extensions R.T of a minimal counterexample, including non-abelian R."
 },
 {
  "file": "ErdosProblems/734.lean",
  "open": [
   "erdos_734"
  ],
  "claims": [
   "issue 921 (closed, 2025-10-09, mo271): Erdős Problem 734 https://github.com/google-deepmind/formal-conjectures/issues/921",
   "pull request 10541 (closed, 2026-12-14, mrsoarer-rgb): feat(ErdosProblems/734): add (3-o(1))sqrt(n) lower bound and EDFP 1985 refutation https://github.com/google-deepmind/formal-conjectures/pull/10541"
  ],
  "second": true
 },
 {
  "file": "OEIS/104320.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/105020.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/105210.lean",
  "open": [
   "conjecture_disjoint_starting_values",
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/109909.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/110475.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/14_44.lean",
  "open": [
   "kourovka_14_44"
  ],
  "earlier": "no_progress, tractability 2: The formal statement is faithful. A coprime factorization makes A and B complementary Hall subgroups. In commuting-probability form the claim is cp(G) <= cp(A)cp(B), and cp(G) <= min(cp(A),cp(B)) holds anyway, so a counterexample needs A and B both non-abelian. For G = V x| H, I wrote k(G) = (1/|H|) * sum over commuting pairs (x,y) in H of |C_V(x,y)|, which shows V must be small compared with H. Reid (arXiv:0810.5494) shows a minimal soluble counterexample has Fitting height at least 3 and order at least 2000, and v52 lists the problem open. No GAP or Magma is available here, so no meaningful search for a counterexample was possible. Next step suggested: Search soluble groups of Fitting height 3 and order at least 2000, of the form V x| (W x| U) with small modules V, using the commuting-pair formula. This needs GAP."
 },
 {
  "file": "OEIS/111114.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/113010.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/14_76.lean",
  "open": [
   "kourovka_14_76"
  ],
  "earlier": "no_progress, tractability 1: The formal statement is faithful. Any N <= H containing every commutator of H is normal in H, `relIndex` equals [H:N], a natural-number constant is equivalent to a real one, and trivial P is correctly excluded. Sabatini (Proc. AMS 2022, arXiv:2107.13506) shows every finite group has a class-2 subgroup of order at least |G|^{1/(32 log log |G|)}. His sharpness examples come from Dixon's bound for soluble subgroups of symmetric groups, not from p-groups. His Conjecture 6 is stated as equivalent to 14.76, so the p-group question remains open. The best general bound for p-groups is |P|^{1/(1 + log log |P|)}, from the derived-length bound. No progress. Next step suggested: Look for p-groups of large derived length in which every abelian section is small, which would answer the question negatively, or prove an |P|^c bound for p-groups of bounded rank."
 },
 {
  "file": "Kourovka/15_29.lean",
  "open": [
   "kourovka_15_29"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: DihedralGroup 4 has order 8, and the trivial group is excluded. The problem is open, with no annotation in Kourovka v52. Known partial results: Cutolo answers negatively for class 2 and for powerful p-groups, and Cutolo-Smith-Wiegold treat groups of maximal class. For odd p the automorphism group is a p-group only rarely; the smallest such order is p^6 (Curran). No feasible search or line of attack without GAP-scale computation."
 },
 {
  "file": "Kourovka/15_3.lean",
  "open": [
   "kourovka_15_3"
  ],
  "earlier": "no_progress, tractability 1: The FDRep formalization is faithful: Simple means irreducible, an injective rho means faithful, and finrank > 1 means non-linear. This is Isaacs' conjecture that solvable groups have no irreducible products of two faithful non-linear irreducible characters. It is open, with no Kourovka v52 annotation. It is known for M-groups and small Fitting height (a 2009 paper), and Isaacs showed a counterexample needs large Fitting height. No attack attempted."
 },
 {
  "file": "Kourovka/15_51.lean",
  "open": [
   "kourovka_15_51"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: IsMulTorsion means every element has finite order, and commutator G is the derived subgroup. The problem is open, with no Kourovka v52 annotation. The related Problem 13.34 has a negative answer in general (Deryabina-Kozhevnikov: the derived subgroup can be non-periodic for [x,y]^n = 1). A counterexample would need a periodic monster-type construction, and a proof would need Burnside-type theory. Not attempted."
 },
 {
  "file": "OEIS/115257.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/117545.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/119591.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/145355.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "OEIS/153330.lean",
  "open": [
   "conjecture1",
   "conjecture3",
   "conjecture4"
  ],
  "claims": [
   "pull request 10156 (open, 2026-12-10, SatoriYoukai): feat(OEIS/153330): cite a solution of conjecture 2 [conjecture2] https://github.com/google-deepmind/formal-conjectures/pull/10156",
   "issue 6566 (closed, 2026-09-24, tadamcz): OEIS/153330: `conjecture4` ranges over all integers `m`, so a value that never occurs makes the ratio 0 and contradicts `conjecture3` [conjecture3, conjecture4] https://github.com/google-deepmind/formal-conjectures/issues/6566"
  ],
  "second": true
 },
 {
  "file": "OEIS/159829.lean",
  "open": [
   "conjecture2"
  ],
  "second": true
 },
 {
  "file": "Kourovka/16_22.lean",
  "open": [
   "kourovka_16_22"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful: E is the subgroup of SL_2 generated by transvections, and E = top means SL_2 = E_2. The problem asks whether SL_2(Z[x,1/x]) is generated by elementary matrices. It is well known and still open: Knudson 2008 and Abramenko 2008 call it open (even finite generation of SL_2(Z[t,t^{-1}]) is open), Bachmuth-Mochizuki 1982 do not cover Z, and Kourovka v52 has no annotation. Suslin's theorem settles n >= 3 only. No attack attempted."
 },
 {
  "file": "OEIS/182126.lean",
  "open": [
   "conjecture1",
   "conjecture2",
   "conjecture3"
  ],
  "second": true
 },
 {
  "file": "OEIS/185150.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/20_51.lean",
  "open": [
   "kourovka_20_51"
  ],
  "claims": [
   "issue 8095 (open, 2026-11-19, veljjanoski): Open PRs that add the same new file (32 sets) https://github.com/google-deepmind/formal-conjectures/issues/8095",
   "pull request 10815 (open, 2026-12-19, SohaibAli9): feat(Kourovka/20_51): add Palomar-verified large and small odd partial variants [kourovka_20_51] https://github.com/google-deepmind/formal-conjectures/pull/10815"
  ],
  "earlier": "partial, tractability 2: Not resolved; the partial result is rigorous but modest. (1) Since k(G×Z_m) = k(G)·m and Z_19⋊Z_3 has 9 classes, the statement for all odd t > 3 is equivalent to the statement for primes t >= 5. (2) For an odd prime power q = 1 + r(t-r) with odd r >= 3, the Frobenius group F_q ⋊ mu_r is non-abelian of odd order with r + (q-1)/r = t classes. (3) For every prime t with 5 <= t <= 10^6 (78,496 primes) some odd r gives a prime power q. The largest minimal r needed is 109, at t = 588061. Primality was tested with sympy, which is deterministic in this range, and class numbers of small cases were confirmed by brute force. So the answer is yes for every odd t > 3 that is a power of 3 or has a prime factor in [5, 10^6]. The general case looks like a problem about prime values of a quadratic polynomial; every richer group family I tried still has multiplicative prime-power constraints. Novelty is uncertain, since small t were probably checked before. Next step suggested: Look for a family of odd-order groups whose class number is linear in an unconstrained parameter, or accept the problem as number-theoretic; the computation could be extended further."
 },
 {
  "file": "OEIS/191004.lean",
  "open": [
   "conjecture_1",
   "conjecture_2",
   "conjecture_3"
  ],
  "second": true
 },
 {
  "file": "Kourovka/20_70b.lean",
  "open": [
   "kourovka_20_70b"
  ],
  "earlier": "no_progress, tractability 0: The formalization is faithful: condition C_{2,n} implies every finitely generated subgroup is finite, and n = 0 is vacuous because subgroups are non-empty. Olshanskii's question, a strengthening of the restricted Burnside setting, is still open in v52. It is a famous hard problem and I made no attempt."
 },
 {
  "file": "Kourovka/21_114.lean",
  "open": [
   "kourovka_21_114"
  ],
  "earlier": "no_progress, tractability 2: The formalization is faithful: `commutator H` elaborates to the commutator subgroup of the subtype H, so its index is |H:H'|. The same question is Question A of Lisi–Sabatini (arXiv:2203.12021). Their only explicit family, C_{p^n} ⋊ Syl_p(Aut C_{p^n}), is metabelian with unbounded nilpotency class. Weak ab-maximality is invariant under isoclinism, and the problem reduces to p-groups. An elementary observation: for weakly ab-maximal G and any H containing G', |G':H'| <= |G:H|; in particular |G':M'| <= p for every maximal subgroup M. This does not bound derived length. Open. Next step suggested: Search small p-groups (order 2^6–2^8, 3^6) for weakly ab-maximal stem groups of derived length 3 to look for a pattern."
 },
 {
  "file": "Kourovka/21_2.lean",
  "open": [
   "kourovka_21_2"
  ],
  "earlier": "no_progress, tractability 1: The formalization is faithful (G ≃ S with orderOf x dividing orderOf (f x)); the prime-cyclic S case is trivial. Still open in v52. By hand: for S = A5, counting order-5 elements forces 6 Sylow 5-subgroups, so G ≅ A5. For S = PSL(2,7), G has 8 Sylow 7-subgroups, 28 Sylow 3-subgroups and no elements of order 6 or 14; a minimal-normal-subgroup argument then rules out every non-simple G. In general this is a Thompson-type problem that needs CFSG-level analysis. I found no literature resolution; arXiv:2607.17477 treats the related problem 19.25, not this one."
 },
 {
  "file": "OEIS/195441.lean",
  "open": [
   "conjecture"
  ],
  "second": true
 },
 {
  "file": "Kourovka/21_26.lean",
  "open": [
   "kourovka_21_26"
  ],
  "earlier": "no_progress, tractability 2: The formal statement is faithful. Minimal P a means P a ∧ ∀ b, P b → b ≤ a → a ≤ b, applied to the family {H_p ⊓ H_p^g}, which is exactly inclusion-minimality. Equivalent reformulation used for analysis: P_p ∩ P_p^g is the stabilizer in P_p of the point P_p^g in the conjugation action on Syl_p(G), so the conjecture asks that the G-orbit of the Sylow tuple meet the product of the sets of points with minimal P_p-stabilizers. Status: still open in general. Proved cases: groups of order p^a q^b and groups transitive on DS(G) [LS26]; Sym(n) and Alt(n) for large n [LS26], with a Magma check for n ≤ 40; solvable groups whose every quotient satisfies (*) [HLRS26, arXiv:2609.28403, Sept 2026], including all groups of odd order; all finite simple groups [BH25, HLRS26]. Open: solvable groups with a 'bad' quotient (e.g. F_3^2 ⋊ D_8 type) and non-solvable non-simple groups. Counterexamples reduce away under direct products, and simple V ⋊ H constructions with a new coprime prime decouple and satisfy the conjecture. No GAP is available here and no computer search was run. Next step suggested: Search the bad case by computer (GAP SmallGroups): solvable groups with at least 3 primes and a quotient failing (*)_2 or (*)_3, plus small non-solvable non-simple groups such as almost simple groups and wreath products. Use the reformulation: find g with g·P_p in the minimal-stabilizer set M_p for every p."
 }
]
return await workflow({ scriptPath: root + '/cloud/swarm.js' }, { root, lab: A.lab, slice: 'q05', files })
