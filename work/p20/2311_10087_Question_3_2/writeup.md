> **Already settled elsewhere** (found in a second search; this replaces any statement below that no earlier solution is known).
> Beker's Question 3.2 was answered (yes) by the GitHub user xiao-qiu-qiu, repository bernoulli-concentration-lean, release v1.0.0, commit 0267e9a of 16 Dec 2026, with a manuscript and a Lean 4 proof. The Lean statement `beker_question_3_2` was read and says the same; no sorry or axiom was found in its sources; the proof was not rebuilt here. The argument in this folder was found independently, but must not be presented as the first.

# Random subsets of [n] have quadratically many consecutive sums

**Source.** A. Beker, *On a problem of Erdős and Graham about consecutive sums in strictly increasing sequences*, arXiv:2311.10087v1, Question 3.2.

**Statement.** For a = (a_1,...,a_k) let S(a) = { a_u + ... + a_v : 1 ≤ u ≤ v ≤ k }. Question 3.2: is it true that for any p in (0,1) there is c > 0 such that, if A = {a_1 < ... < a_k} is a p-random subset of [n] (each element kept independently with probability p), then |S(a)| ≥ c n² with high probability as n → ∞?

**Verdict.** Yes (claimed proof, below; not yet formalized or refereed). The constant c depends on p, as the question allows.

## 0. Conventions

Fix p in (0,1); put q0 = 2p(1-p) ≤ 1/2. C, C1, C2, ..., c1 > 0 depend only on p; n is large in terms of p. ξ_i = 1[i ∈ A] are independent. P(x) = sum of the a ∈ A with a ≤ x. An "interval of length w" is a set of w consecutive integers. For g: Z → [0,∞) let M_w(g) be the supremum of Σ_{s∈I} g(s) over intervals I of length w. "Whp" means with probability 1 - o(1).

## 1. Reduction

Let A1 = A ∩ (n/8, n/4], A2 = A ∩ (n/2, n]. For u ∈ A1, v ∈ A2, P(v) - P(u) is the sum of the elements of A in (u,v], a consecutive sum. Let F = A1 × A2 and

 ρ(s) = #{ (u,u') ∈ A1² : u < u', P(u') - P(u) = s },  X = Σ_{v<v', v,v' ∈ A2} ρ(P(v') - P(v)).

If (u,v) ≠ (u',v') in F have P(v)-P(u) = P(v')-P(u'), then P(v')-P(v) = P(u')-P(u). As P is strictly increasing on A, this common value is nonzero and v'-v, u'-u have the same sign. So the number of ordered pairs of members of F with equal sums is exactly |F| + 2X, and Cauchy–Schwarz gives

 |S(a)| ≥ |F|² / (|F| + 2X).  (1)

Whp |F| ≥ p²n²/20 (law of large numbers; the mean of |A1||A2| is about p²n²/16), and |F| ≤ n². Hence it suffices to prove:

**Theorem.** There is an absolute constant C* (6002 works) with X ≤ C* n² whp.

Then c = (p²/20)² / (1 + 2C*) works.

## 2. A smoothing lemma

**Lemma 1.** Let K ≥ 1, G = ⌈√K⌉, w = G³, and let B_1,B_2,B_3 be independent Bin(K,1/2). For all g: Z → [0,∞) and b ∈ Z,
 E g(b + B_1 + G B_2 + G² B_3) ≤ (343/w) M_w(g).

*Proof.* Let f be the probability mass function of Bin(K,1/2). It is unimodal and max f ≤ 1/√K ≤ 2/G, since G ≤ 2√K. (In fact max f ≤ 1/√K.) Cut Z into cells [Gc, Gc+G) and let β(c) be the maximum of f on cell c. Let c* be a cell containing a mode. If c ≤ c*-2, then f is nondecreasing up to cell c+1, so β(c) is at most the average of f on cell c+1 (which lies left of cell c*); if c ≥ c*+2, β(c) is at most the average of f on cell c-1. The cells used are distinct, so these β(c) sum to at most 1/G. The three remaining cells contribute at most 3·2/G. So Σ_c β(c) ≤ 7/G.
Write B_i = G c_i + y_i with 0 ≤ y_i < G. For fixed (c_1,c_2,c_3) the map (y_1,y_2,y_3) ↦ y_1 + G y_2 + G² y_3 is a bijection onto {0,...,G³-1}. So the contribution of (c_1,c_2,c_3) to the expectation is at most β(c_1)β(c_2)β(c_3) M_w(g). Sum over c_1,c_2,c_3. ∎

**Lemma 2.** Let c0 = q0/40, c1 = q0/160. Let T be a set of ℓ consecutive positive integers and 1 ≤ K ≤ c0 ℓ, G = ⌈√K⌉, w = G³. Let g: Z → [0,∞) be bounded, and let g and b ∈ Z be determined by A \ T. Then
 E[ g(b + Σ_{a ∈ A∩T} a) | A \ T ] ≤ (343/w) M_w(g) + 3 e^{-c1 ℓ} sup g.

*Proof.* Since K ≥ 1, ℓ ≥ 80. Take three disjoint subblocks T_1,T_2,T_3 of T of M = ⌊ℓ/3⌋ ≥ ℓ/5 consecutive integers. Let g_1,g_2,g_3 = 1, G, G². Here G² ≤ 4K ≤ ℓ/20, so 2g_i ≤ M. Each run of 2g_i consecutive integers splits into g_i pairs {x, x+g_i}, so T_i contains at least g_i⌊M/(2g_i)⌋ ≥ M/4 ≥ ℓ/20 disjoint pairs {x, x+g_i}; fix such pairs. Call a pair *active* if exactly one of its elements is in A; this has probability q0, independently over pairs. The expected number of active pairs in T_i is at least q0ℓ/20 ≥ 2K, so by Chernoff fewer than K are active with probability at most e^{-q0ℓ/160}. If this happens for some i, bound g by sup g.
Otherwise condition on everything (all ξ outside T, all ξ in T off the pairs, which pairs are active, ξ on the inactive pairs, and ξ on the active pairs after the first K in each T_i). In each of the 3K remaining pairs, each of the two elements is the chosen one with conditional probability 1/2, independently, because P(only x) = P(only x+g_i) = p(1-p). So Σ_{a∈A∩T} a = b' + B_1 + G B_2 + G² B_3 with b' fixed and B_i independent Bin(K,1/2). Apply Lemma 1. ∎

## 3. Bounds for ρ

(2) If a pair (u,u') is counted in ρ(s) and (u,u'] has d elements of A, then each of them is in (n/8,n/4], so 4s/n ≤ d < 8s/n.

(3) For given d, list the pairs with d elements by increasing u. Their sums increase strictly, with consecutive differences ≥ d: passing from the elements α_1<...<α_d to α_2<...<α_{d+1} adds α_{d+1} - α_1 ≥ d. So at most 1 + w/d pairs with d elements have their sum in a given interval of length w. In particular ρ(s) is at most the number of integers in [4s/n, 8s/n), so ρ(s) ≤ 4s/n + 1.

**Lemma 3.** If n ≤ w ≤ t, then Σ_{t ≤ s < t+w} ρ(s) ≤ 16w.

*Proof.* If t > n² the sum is 0, since all sums are at most n². Otherwise the relevant d satisfy a ≤ d < 8(t+w)/n ≤ 4a with a = 4t/n ≥ 4. By (3) the sum is at most Σ_{a≤d<4a}(1 + w/d) ≤ (3a+1) + w(1/a + ln 4) ≤ 12n + 1 + 3w ≤ 16w. ∎

**Lemma 4.** With Λ(s) = ⌈4s/n⌉, there is C3 such that, with probability at least 1 - 1/n, for all integers 1 ≤ s ≤ n²,
 ρ(s) ≤ C3 log n · (1 + n Λ(s)^{-3/2}).

*Proof.* Fix s, Λ = Λ(s). Say m is a *hit* if m ∈ A1 and P(m) - P(u) = s for some u ∈ A1, u < m. As u is then unique, ρ(s) is the number of hits. By (2), a hit has at least Λ elements of A in (u,m], so u ≤ m - Λ. Let F_t be the σ-field of ξ_1,...,ξ_t.

*Claim.* For t < m ≤ n/4 and ℓ = min(m-t, Λ): P(m is a hit | F_t) ≤ C1(ℓ^{-3/2} + 1/n).
Since u ≤ m - Λ ≤ m-ℓ, a hit at m implies P(m) - s ∈ Q := {P(u) : u ∈ A1, u ≤ m-ℓ}. Moreover P(m) = P(m-ℓ) + Σ of A∩(m-ℓ,m], and Q, P(m-ℓ) are determined by F_{m-ℓ} ⊇ F_t. Successive members of Q differ by more than n/8, so an interval of length w contains at most 1 + 8w/n of them. If c0ℓ ≥ 1, apply Lemma 2 with T = (m-ℓ,m], K = ⌊c0ℓ⌋ ≥ c0ℓ/2 and g the indicator of Q (translated by s): w ≥ K^{3/2}, and the probability is at most 343/w + 2744/n + 3e^{-c1ℓ}. If c0ℓ < 1 the claim is trivial for C1 ≥ c0^{-3/2}.

Summing the claim over m (for m - t ≤ Λ the exponent sum converges, for m - t > Λ there are at most n terms with ℓ = Λ), for every t:
 E[ #hits in (t, n/4] | F_t ] ≤ U := C2 (1 + n Λ^{-3/2}).
Let H = ⌈2U⌉, τ_0 = 0 and let τ_j be the (jH)-th hit (∞ if there is none); these are stopping times with finitely many values, so the last bound holds at t = τ_j. By Markov P(τ_{j+1} < ∞ | F_{τ_j}) ≤ U/H ≤ 1/2 on τ_j < ∞. Hence P(ρ(s) ≥ jH) ≤ 2^{-j}. Take j = ⌈3 log_2 n⌉ and a union bound over s ≤ n². ∎

Let E1 be the event of Lemma 4. ρ and E1 depend only on A1, which is independent of A2 (sums inside A1 do not involve other elements).

## 4. Short pairs

Let L = ⌈n^{0.9}⌉, X = X_short + X_long, where X_short collects the pairs v < v' with v' - v < L.

**Lemma 5.** On E1, X_short = O(n^{1.9} log n) = o(n²).

*Proof.* Let (v,v'] contain e elements of A; 1 ≤ e ≤ L. For each e there are at most n such pairs (v,v'). The sum s = P(v') - P(v) is in (en/2, en], so Λ(s) ≥ 2e, and ρ(s) ≤ 4e+1 ≤ 5e by (3). With Lemma 4, ρ(s) ≤ min(5e, C3 log n (1 + n e^{-3/2})). So
 X_short ≤ n [ C3 L log n + Σ_{e ≤ n^{0.4}} 5e + C3 n log n Σ_{e > n^{0.4}} e^{-3/2} ] = O( n (n^{0.9} + n^{0.8}) log n ). ∎

## 5. Long pairs

Let E2 be the event that every L consecutive integers in (n/2, n] include at least pL/2 elements of A; by Chernoff P(E2) → 1. On E2 every long pair has P(v') - P(v) ≥ (pL/2)(n/2) ≥ s0 := n^{1.7} for large n. Put ρ*(s) = ρ(s) if s ≥ s0 and 0 otherwise, and for integers m ∈ (n/2, n]
 y_m = Σ_{v ∈ A2, v ≤ m-L} ρ*(P(m) - P(v)).
On E2, X_long ≤ Σ_m y_m.

Condition on A1, assuming E1; all further probabilities are over ξ_i, i ∈ (n/2,n]. (P(m)-P(v) depends only on these.) For s ≥ s0, Λ(s) ≥ n^{0.7}, so nΛ^{-3/2} ≤ 1 and ρ* ≤ R := 2C3 log n. So 0 ≤ y_m ≤ nR.

*Conditional mean.* Let G_t be generated by the ξ_i with n/2 < i ≤ t. Take K = ⌈n^{0.7}⌉ ≤ c0 L, G = ⌈√K⌉, w = G³. Then n ≤ w ≤ s0. Each interval I of length w has Σ_I ρ* ≤ 16w: only s ≥ s0 count, so replace I by an interval of length w starting at some t ≥ s0 ≥ w that contains the relevant part of I, and use Lemma 3. For m > n/2 + L and v ≤ m-L, Lemma 2 with T = (m-L, m] and g(x) = ρ*(x - P(v)), b = P(m-L), gives
 E[ y_m | G_{m-L} ] ≤ n (343·16 + 3e^{-c1 L} R) ≤ 6000 n.
For m ≤ n/2 + L, y_m = 0.

*Variance.* Let Y_m = y_m - E[y_m | G_{m-L}]. Y_m is G_m-measurable, so for m' ≥ m + L, E[Y_m Y_{m'}] = E[ Y_m E(Y_{m'} | G_{m'-L}) ] = 0. Also E Y_m² ≤ E y_m² ≤ nR · E y_m ≤ 6000 n² R. By Cauchy–Schwarz for the remaining at most 2Ln pairs (m,m'),
 E (Σ_m Y_m)² ≤ 2Ln · 6000 n² R = O(n^{3.9} log n) = o(n⁴).
By Chebyshev Σ_m Y_m ≤ n² with conditional probability 1 - o(1), uniformly in A1 satisfying E1. Then Σ_m y_m ≤ 6001 n².

So whp X ≤ X_short + X_long ≤ 6002 n². This proves the Theorem, and with (1) the answer to Question 3.2 is yes. ∎

## 6. Remarks

* The point that turns "positive probability" into "whp with one fixed c" is Section 5. An expected-energy bound alone gives, for each ε, only a constant c(ε) with failure probability ≤ ε.
* The argument gives c of order p⁴·10^{-7}; no attempt was made to optimize, and nothing is claimed about an asymptotic constant.

## 7. Numerical checks

`check.py` checks: the cell bound Σβ ≤ 7/G for K < 60 and K = 100, 250; Lemma 1 on random 0/1 functions g; the identity #coincidences = |F| + 2X; (2), ρ(s) ≤ 4s/n + 1 and the window bound of Lemma 3 (as ≤ 12t/n + 1 + 3w); and X/n² for one sample each with p = 0.1, 0.3, 0.5, 0.9 and n = 400,...,3200. X/n² was between 0 and 0.0037, stable in n for fixed p, and max ρ ≤ 7. These are sanity checks and not part of the proof.

## 8. Status and what remains uncertain

* The proof has been checked by its author only; it has not been formalized (see `draft.lean`: statement and deterministic reduction (1), with the probabilistic input left as `sorry`).
* Prior art: tracker lookup, GitHub search and several web searches found no answer to Question 3.2; the hits concern Erdős Problem 356 itself, solved in the source paper. Zenodo, the Palomar registry and Semantic Scholar could not be searched.

## References

* A. Beker, arXiv:2311.10087 (2023).
* J. Konieczny, *On consecutive sums in permutations*, J. Combinatorics (2021), as cited by Beker.
