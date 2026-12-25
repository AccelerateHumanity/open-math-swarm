# p·3^x + p^y = z^2 with p ≡ 1 (mod 3): complete solution

**Source.** M. Buosi, G. S. Ferreira, A. L. P. Porto, *On the exponential Diophantine equation p·3^x + p^y = z^2 with p a prime number*, arXiv:2308.10043. The "Open questions" section at the end asks, for p ≡ 1 (mod 3): (i) which p give a solution, (ii) whether the number of solutions is finite or infinite, and (iii) when the solution is unique. Here N includes 0.

**Precise statement (proved, and checked in Lean).** Let p be a prime with p ≡ 1 (mod 3). Then:

1. Every solution (x,y,z) ∈ N³ has y ∈ {0,1}. (This is the paper's Lemma 1.8.)
2. y = 0: p·3^x + 1 = z² holds iff p + 2 = 3^x and z = p + 1. (The paper's Lemma 1.10, specialised to p ≡ 1 mod 3.)
3. y = 1: a solution exists iff 3^x + 1 = p·w² for some odd x and some w. The solution is then (x, 1, p·w).
4. **(new)** There is at most one solution with y = 1.
5. Hence the equation has at most 2 solutions. It has exactly 2 iff p = 3^k − 2 and 3^x + 1 = p·w² for some odd x. Example: p = 7, with solutions (2,0,8) and (3,1,14).

Answers to the questions: the number of solutions is always finite (at most 2). A solution exists iff p + 2 is a power of 3 or p is the squarefree part of 3^x + 1 for some odd x. The solution is unique iff exactly one of these two conditions holds.

**Verdict: claimed_proof.** The Lean file `solution.lean` is accepted by the checker (id `own_arXiv_2308_10043_Open_questions_end_of_e117ba3a`). It formalises points 1 to 4 and also `encard ≤ 2` for the solution set.

**Correction to the paper.** Remark 1.16 should read "(q, w) solves 3^x + 1 = p·w² iff (q, 1, p·w) solves (8)". As printed, it has "(q, 2)" and "2p".

## Proof of 4

*Reduction.* Suppose p·3^x + p = z². Then p | z, so z = p·w and 3^x + 1 = p·w².
- If x is even, then 3^x + 1 ≡ 2 (mod 4). But p·w² mod 4 is 0 or p mod 4, and p mod 4 ∈ {1,3}. So x must be odd.
- Write x = 2m + 1 and b = 3^m. Then p·w² − 3b² = 1, with w, b > 0.

So point 4 follows from the claim below.

**Claim.** Let p ≥ 2 with 3p not a square. Then p·a² − 3b² = 1 has at most one solution in positive integers with b a power of 3.

*Pell structure.* Let d = 3p and let u = A + B√d be the fundamental solution of A² − d·B² = 1. A solution (a,b) corresponds to the "mixed" element ε = a√p + b√3. Its square is ε² = (pa² + 3b²) + 2ab√d, which is a positive Pell solution, so ε² = u^n for some n ≥ 1.
- n is odd. If n = 2m, then (u^{-m}·ε)² = 1. But u^{-m}·ε = a'√p + b'√3 with pa'² + 3b'² = 1 and a'b' = 0, which is impossible for p ≥ 2.
- Write n = 2m + 1. Then ε0 := u^{-m}·ε satisfies ε0² = u. After changing signs, ε0 = a0√p + b0√3 with a0, b0 > 0 and p·a0² − 3b0² = 1. So u = (p·a0² + 3b0²) + 2a0·b0·√d.
- Every positive solution (a,b) is then a "coordinate" of u^m·ε0 for some m ≥ 0: the elements ε and u^m·ε0 have equal squares, and both have nonnegative coordinates. Concretely, b = X_m·b0 + p·Y_m·a0, where u^m = X_m + Y_m√d.

*The sequence.* Since u² = 2A·u − 1 and 2A = 2 + 12b0², the numbers b_m := X_m·b0 + p·Y_m·a0 satisfy b_m = b0·L_m, where q = 1 + 4b0² and

  L_0 = 1,  L_1 = 3q,  L_{m+2} = (3q − 1)·L_{m+1} − L_m.

Here b_1 = A·b0 + 2p·a0²·b0 = 3b0·(1 + 4b0²), because p·a0² = 1 + 3b0².

*Key congruence.* Direct expansion gives L_{m+3} − L_m = 3q·((3q − 2)·L_{m+1} − L_m). So L_m mod 3q has period 3, running through the residues 1, 0, −1. Also L_m is strictly increasing with L_m > 1 for m ≥ 1.

*Conclusion.* Suppose m ≥ 1 and b0·L_m is a power of 3. Then L_m = 3^f, and:
- If L_m ≡ ±1 (mod 3q), then 3 ∤ L_m, so L_m = 1. This contradicts L_m > 1.
- If L_m ≡ 0 (mod 3q), then q | 3^f. But q ≥ 5 and 3 ∤ q (since 1 + 4b² ≢ 0 mod 3), a contradiction.

So every solution whose b is a power of 3 has m = 0, that is b = b0. This proves the claim. ∎

(In Lehmer-sequence language, L_m = u_{2m+1}/u_1 for the Lehmer pair with (α+β)² = 4p·a0² and αβ = 1. The argument shows that 3 | u_k iff 3 | k, and that u_3 = 3(1 + 4X0²) | u_k. No primitive-divisor theorem is needed.)

## Verification
- `search.py`: for primes p ≡ 1 (mod 3) with p < 2·10^5 and x < 300, the only y = 1 solutions are p = 7, 61, 547 (x = 3, 5, 7, w = 2), one per p. The y = 0 solutions are exactly those with p + 2 = 3^k.
- `solution.lean`: a full formal proof of `Swarm.Statement`, using Mathlib's `Pell.IsFundamental.eq_pow_of_nonneg`. Axioms: propext, Classical.choice, Quot.sound.

## Uncertainty and prior art
- The prior-art lookup (prior.py) found no hits. GitHub search was rate-limited, and Zenodo, Palomar and Semantic Scholar were blocked.
- Web searches found no follow-up that settles the question.
- The uniqueness for p·w² − 1 = 3^n may be implicit in classical work on D1·x² + D2 = λ·k^n and on a·x² − b·y² = 1 with y a prime power (Le, Bugeaud–Shorey and others). I could not confirm a statement that covers exactly this case. The argument here is self-contained and machine-checked.
- Whether infinitely many p ≡ 1 (mod 3) admit a solution is not addressed. It depends on the squarefree parts of 3^x + 1, and is out of reach.
