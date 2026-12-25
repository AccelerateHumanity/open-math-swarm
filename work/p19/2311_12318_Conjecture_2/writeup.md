# arXiv:2311.12318 (Y. Meng, "A note on cube-free problems"), Conjecture 2: disproved

## Statement (as in the paper)
For a multiset S = {a_1,...,a_d} in Z_N, the projective d-cube is Σ*S = { Σ_{i∈I} a_i : ∅ ≠ I ⊆ [d] }.
A ⊆ Z_N is *d-cube-free* if Σ*S ⊄ A for every multiset S of size d.
**Conjecture 2.** If A ⊆ Z_N is d-cube-free and d | N, then |A| ≤ (d−1)N/d.
(The paper proves it for d = 3, for d the smallest prime factor of N, and for N a prime power. The bound is attained by {a : d ∤ a}.)

## Verdict: false. Counterexample: d = 5, N = 80, |A| = 65 > 64
A = { x ∈ Z_80 : x mod 16 ∉ {0, 4, 12} }. Then |A| = 80 − 3·5 = 65 > 4·80/5 = 64, and 5 | 80.

**Claim.** A is 5-cube-free.

*Reduction.* Reduction mod 16, Z_80 → Z_16, is a group homomorphism, so it maps the cube Σ*S onto the cube Σ*π(S).
So it is enough to show: **any a_1,...,a_5 ∈ Z_16 have a nonempty subset sum in B = {0,4,12}.**

*Proof of the Z_16 statement (by hand; also checked by exhaustive computer search and in Lean).*
Suppose no nonempty subset sum lies in B. A subset sum ≡ 0 (mod 4) lies in {0,4,8,12}, so it must equal 8.
(i) There are no two disjoint nonempty subsets I, J whose sums are both ≡ 0 mod 4: both sums would be 8, and the sum over I∪J would be 16 = 0 ∈ B.
(ii) Any 4 elements of Z_4 have a nonempty zero-sum subset (by pigeonhole on the prefix sums). If some a_i ≡ 0 mod 4 then {i} and a zero-sum subset of the other four contradict (i). So every residue r_i = a_i mod 4 lies in {1,2,3}.
(iii) Using (i), list the residue patterns of size 5 that have no two disjoint zero-sum subsets mod 4. Up to negation (x ↦ −x preserves B), they are (1,1,1,1,1), (1,1,1,1,3), (1,1,1,1,2) and (1,1,1,2,2). If a 1 and a 3 both occur, the other three elements must be zero-sum-free, which forces {1,1,1} or {3,3,3}. Three 2s give a pair {2,2} with no zero-sum-free complement. And so on.
(iv) Now take each pattern in turn. Every zero-sum-mod-4 subset sums to exactly 8 in Z_16.
- (1,1,1,1,1): every 4-subset sums to 8, so all a_i are equal to some x with 4x = 8. Then x ≡ 2 mod 4, a contradiction.
- (1,1,1,1,3) with the 3-element c: each x_i + c = 8, so all x_i are equal to some x, and 4x = 8 forces x ≡ 2 mod 4. Contradiction.
- (1,1,1,1,2) with the 2-element y: x_i + x_j + y = 8 for all i < j, so all x_i are equal, and 4x = 8 again. Contradiction.
- (1,1,1,2,2) with y_1, y_2: x_1 + x_2 + y_1 = 8 = x_1 + x_2 + y_2, so y_1 = y_2. Then y_1 + y_2 = 8 gives 2y_1 = 8, so y_1 ∈ {4,12} ⊂ B. Contradiction. ∎

Equivalently, B = Z_80 \ A has only 15 < 80/5 = 16 elements, yet it meets every projective 5-cube.

## Verification
- `verify.py` checks all 16^5 tuples in Z_16 by brute force. It also runs an exhaustive DFS over all multisets in Z_80, which finds no 5-cube in A, and it confirms |A| = 65.
- **Lean (accepted, PASS id `own_arXiv_2311_12318_Conjecture_2_ea5fa200`)**: `solution.lean` proves `¬ Statement`. `Statement` is the conjecture with the paper's definitions: indexed families a : Fin d → ZMod N, sums over nonempty I, 0 < N, 0 < d, d ∣ N, and the bound in ℚ. The Z_16 fact is proved by a pruned `decide +kernel` search (generator: `gen_lean.py`). Axioms used: propext, Classical.choice, Quot.sound.

## Further counterexamples (computer search, `gcdunion.cpp`, sets invariant under units)
- Remark: if A ⊆ Z_M is d-cube-free, then so is its preimage in Z_{dM}, with the same density. So Conjecture 2 is equivalent to "d-cube-free density ≤ 1 − 1/d in every Z_M". This is why sets in Z_M with d ∤ M also give counterexamples.
- d = 5: B = {x ≡ 0,4,12 mod 16} (density 3/16 < 1/5) in every Z_{16k}.
- d = 7: Z_24 with |A| = 21 (density 7/8 > 6/7), lifting to Z_168. Also Z_36 with |A| = 31.
- d = 8: Z_72, B = {0,6,24,30,36,42,48,66}, |A| = 64 > 63, with 8 | 72 directly. This was checked independently by `verify_d8.py`.
- Among unit-invariant sets with N ≤ 240, none was found for d = 4 or d = 6. Exact CP-SAT runs (`allM.py`, all M, not only d | M) found no violation for d = 3 (M ≤ 40), d = 4 (M ≤ 52, a few M not solved to optimality) or d = 6 (M ≤ 41).

## Remaining open
The conjecture's status for d = 4 and d = 6 is not settled here. Larger counterexamples there have not been excluded.

## References
Y. Meng, A note on cube-free problems, arXiv:2311.12318 (v2). Prior-art lookup (prior.py, web search) found no resolution of Conjecture 2. Zenodo, Semantic Scholar and the Palomar registry could not be reached from this machine.
