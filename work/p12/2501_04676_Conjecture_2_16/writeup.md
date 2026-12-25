# Conjecture 2.16 of arXiv:2501.04676 is false

**Source.** Á. Castañeda, C. A. Gallegos, N. Jara, *Discrete μ-dichotomy spectrum: beyond uniformity and new insights*, arXiv:2501.04676v1, Conjecture 2.16 (definitions: Section 2, Definitions 2.1, 2.2).

**Verdict.** Disproved, by a very short example: the scalar system of the paper's own Example 2.12 times the 2×2 identity. The same pair of projectors refutes both the commutation claim and the dichotomy "(i) or (ii)". Lean 4 proof: `solution.lean`.

## Statement

For A : Z → M_d(R) and x(n+1) = A(n)x(n), an invariant projector is a map P : Z → M_d(R) of idempotents with A(n)P(n) = P(n+1)A(n) for which A(n) : ker P(n) → ker P(n+1) is an isomorphism. A growth rate is a non-decreasing μ : Z → (0,∞), μ(0)=1, μ → ∞ at +∞, μ → 0 at −∞. The system has a slow nonuniform μ-dichotomy (sNμD) with P if for some K ≥ 1, α < 0, β > 0, θ, ν ≥ 0

- ‖Φ(k,n)P(n)‖ ≤ K (μ(k)/μ(n))^α μ(n)^{sgn(n)θ} for k ≥ n,
- ‖Φ(k,n)[Id−P(n)]‖ ≤ K (μ(k)/μ(n))^β μ(n)^{sgn(n)ν} for k ≤ n.

**Conjecture 2.16.** If P and P̃ are both invariant projectors with which the system has sNμD, then P(n)P̃(n) = P̃(n)P(n) for every n ∈ Z. Moreover, in that case, one of the following holds: (i) for every n ∈ N there is ξ ≠ 0 with P(n)ξ = ξ and P̃(n)ξ = 0; (ii) P(n) = P̃(n) for every n ∈ N.

## Counterexample

Let d = 2, μ(n) = e^n, A(n) = e·I for n < 0 and A(n) = e^{−1}·I for n ≥ 0. Then Φ(k,n) = e^{|n|−|k|} I for all k, n.

(Example 2.12 prints the switch at n = −1 instead of n = 0, which does not match its fundamental operator X(n) = e^{−|n|}; we use the A belonging to that X. This does not affect the idea.)

**Claim.** The system has sNμD with every constant idempotent Q. As A(n) is a nonzero multiple of I, Q is an invariant projector. Put K = 1+‖Q‖+‖I−Q‖, α = −1, β = 1, θ = ν = 2. Note μ(n)^{2 sgn(n)} = e^{2|n|}.

- For k ≥ n: |n|−|k| ≤ −(k−n)+2|n|, since k−n ≤ |k|+|n|. So ‖Φ(k,n)Q‖ ≤ K e^{−(k−n)} e^{2|n|}.
- For k ≤ n: |n|−|k| ≤ (k−n)+2|n|, since n−k ≤ |n|+|k|. So ‖Φ(k,n)(I−Q)‖ ≤ K e^{k−n} e^{2|n|}. ∎

Take the constant projectors P = [[1,0],[0,0]] and P̃ = [[1,0],[1,0]]. Both are idempotent, and PP̃ = P ≠ P̃ = P̃P. So the commutation claim fails, at every n.

Further, im P = ⟨(1,0)⟩, ker P = ker P̃ = ⟨(0,1)⟩ and im P̃ = ⟨(1,1)⟩. Hence im P ∩ ker P̃ = 0 and im P̃ ∩ ker P = 0, while P ≠ P̃. So neither (i), in either order of the projectors, nor (ii) holds for this pair.

**Remarks.**
1. Read literally, the "moreover" part also fails for commuting projectors: for d = 1 and the same scalar system, P = 0 and P̃ = 1 both work, im P = 0 and P ≠ P̃. If (i) is made symmetric in P and P̃, it does hold for commuting pairs: if im P ∩ ker P̃ = im P̃ ∩ ker P = 0 and PP̃ = P̃P, then P(I−P̃) and P̃(I−P) vanish, so P = PP̃ = P̃.
2. The same example works for d ≥ 2 by adding coordinates. For d = 1 commutation is trivial.

## Lemma 2.17 does not need the conjecture

The paper wanted the conjecture for Lemma 2.17: sNμD and USP (no nontrivial bounded solution) imply UPP (uniqueness of the projector), im P = S and ker P = U. This holds unconditionally, by counting dimensions. Let S(n) be the subspace of ξ with bounded forward orbit and U(n) that of ξ having some bounded backward orbit. By the paper's Lemma 2.6, im P(n) ⊂ S(n) and ker P(n) ⊂ U(n). Under USP, S(n) ∩ U(n) = 0, since joining the two orbits of a common vector gives a bounded solution. So dim S(n) + dim U(n) ≤ d = dim im P(n) + dim ker P(n), and both inclusions are equalities. Image and kernel determine P(n), so P is unique. ∎

This implication is not new here: it is already proved in Lean, for invertible systems, as `usp_gives_splitting` in Left to Solve pull request 158288. The converse (UPP implies USP, part of Conjecture 2.15) is refuted there.

## Checks

- `verify.py` checks the exponent inequalities for |k|, |n| ≤ 60 and the matrix identities.
- `solution.lean` proves `¬ Statement`; A(n) may be singular in the statement, and Φ(k,n)(Id−P(n)) for k ≤ n is defined through the inverse on the kernels. It also contains `no_alternative` (failure of (i) in both orders and of (ii)). The remarks and the section on Lemma 2.17 are not formalized in this file.

## Prior art

Eight pull requests of lefttosolve2/open-math-agents name the paper. The six that contain a proof file for it (104348, 158050, 158288, 240952, 291089, 306928) and the statement in 104283 concern Conjecture 2.15 only. At the time of the check the last one, 188919, contained no changed file for this paper. Web searches found no paper on Conjecture 2.16. Zenodo, the Palomar registry and Semantic Scholar could not be searched, and some GitHub searches were refused by rate limits.

The idea (Example 2.12 times the identity) is immediate, so others may have noticed it independently.
