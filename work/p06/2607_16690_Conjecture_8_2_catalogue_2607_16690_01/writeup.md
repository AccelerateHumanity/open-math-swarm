# Conjecture 8.2 of arXiv:2607.16690 is true

**Source.** Andrew Y.Z. Wang and Lei Zhang, *Euler's partition theorem and lecture hall partition theorem*, arXiv:2607.16690v1 (18 July 2026), Section 8.3.

**Statement.** Let λ be a nonempty partition into odd parts whose largest part occurs exactly r times, and let π = φ(λ). Then r = r_π.

**Verdict.** Proved. The Lean 4 proof is `solution.lean`, accepted by the checker with id `own_arXiv_2607_16690_Conjecture_8_2_8e516b9b` (axioms: propext, Classical.choice, Quot.sound). The same argument reproves the lecture hall part of Theorem 1.8, ℓ_h(π) = (largest part + 1)/2.

## Definitions

* Blocks: let t be the largest part. All parts equal to t or t-2 form a block; remove it and repeat. A block has weight 1 if it consists of 1's only, otherwise 2. b_o(λ) is the sum of the weights.
* τ changes one largest part t of every block to t-2 (removes a 1 if the block has weight 1).
* s(λ) = (b_o(λ), b_o(τλ), ...), and π_i is the number of entries of s(λ) that are ≥ i. π = (π_1 > ... > π_k).
* m_j = π_j - π_{j+1}, with π_{k+1} = 0. ℓ_h(π) is the least N for which π padded with zeros to length N is a lecture hall partition; ℓ_h(π) = max_j (⌈π_j/m_j⌉ + j - 1) (Theorem 4.2).
* For 1 ≤ j ≤ k write uniquely π_j = (l_j - j) m_j + r_j with 1 ≤ r_j ≤ m_j, so l_j = ⌈π_j/m_j⌉ + j - 1. Call (l_j, r_j) the *candidate* of j.
* The lecture hall position is the smallest j with l_j = ℓ_h(π) and r_j maximal among those. The paper writes r_π ≡ π_j (mod m_j), r_π > 0; this means the representative in {1, ..., m_j} (Remark 4.6, Figure 6), i.e. r_π = r_j.

So (ℓ_h(π), r_π) is the lexicographic maximum of the candidates. It has to be shown that

> **Theorem.** If the largest part of λ is 2N-1 with multiplicity r, then (N, r) = lexmax_j (l_j, r_j).

## Proof

### 1. Levels

Let D(λ) be the set of largest parts of the blocks. It is characterised by: t ∈ D(λ) iff t ∈ λ and t+2 ∉ D(λ). If f_t is the multiplicity of t in λ and f'_t that in τ(λ), then

f'_t = f_t - [t ∈ D(λ)] + [t+2 ∈ D(λ)].  (1)

For odd t put b_t(λ) = 2·#{x ∈ D(λ): x > t} + [t ∈ D(λ)]. Then b_1 = b_o, b_t is odd iff t ∈ D(λ), and

b_t = b_{t+2} + [t ∈ D] + [t+2 ∈ D], where at most one bracket is 1.  (2)

**Lemma 1.** b_t(λ) - b_t(τλ) ∈ {0, 1}; it is 1 iff exactly one of t ∈ D(λ), t ∈ D(τλ) holds.

*Proof.* Downward induction on t; for large t everything is 0. Write a, a' for the brackets [t ∈ D(λ)], [t ∈ D(τλ)] and A, A' for those at t+2. By (2) and induction the difference at t is [A ≠ A'] + (A - A') + (a - a').
* A = A' = 0: here a = [f_t > 0]. As f'_t = f_t - a ≤ f_t, a = 0 forces f'_t = 0 and a' = 0. So the difference a - a' equals [a ≠ a'].
* A = 1, A' = 0: a = 0, and f'_t = f_t + 1 > 0, so a' = 1. The difference is 1 + 1 - 1 = 1.
* A = A' = 1: a = a' = 0. The difference is 0.
* A = 0, A' = 1: a' = 0. The difference is 1 - 1 + a = a. ∎

Fix t and read the orbit λ, τλ, ..., ∅ **backwards in time**. By Lemma 1, b_t grows from 0 by steps 0 or 1. Call the times with b_t = i *run i*. Put

* N(i) = length of run i, P(i) = number of times with b_t ≥ i, so N(i) = P(i) - P(i+1);
* d(i) = number of times in run i with neither t nor t+2 in D ("idle" times, b_{t+2} = b_t).

For t = 1 we have P(i) = π_i and N(i) = m_i. By (2), the analogous quantity P' for level t+2 is

P'(i) = P(i+1) + d(i), hence N'(i) = N(i+1) - d(i+1) + d(i)  (i ≥ 1).  (3)

Let H be the multiplicity f_t. By (1), in backward time H rises by 1 at every time of an odd run. In an even run it falls by 1 at the non-idle times. At an idle time t ∉ D and t+2 ∉ D, so t ∉ λ and H = 0. So H is a queue: odd runs fill it, even runs empty it, and idle times are those with an empty queue. Consequently:

* (a) N(i) ≥ 1 for 1 ≤ i ≤ k (the last run), N(i) = 0 for i > k, and d(i) = 0 for odd i.
* (b) If i ≥ 2 is even and d(i) > 0, then N(i) - d(i) ≥ N(i-1). (The queue is emptied in run i, and it had at least N(i-1) elements after run i-1.)
* (c) If i is odd, and i = 1 or d(i-1) > 0, then N(i+1) - d(i+1) ≤ N(i). (The queue was empty before run i, so it has exactly N(i) elements after it.)

In particular N(i) - d(i) ≥ 1 for 1 ≤ i ≤ k.

### 2. The lexicographic maximum moves by one from level to level

Define candidates (l_j, r_j) for P at any level as for π. The following is immediate:

**(D)** If m = N(j) ≥ 1, q ≥ 0, ρ ≥ 1 and P(j) ≥ qm + ρ, then (l_j, r_j) ≥ (j+q, ρ) lexicographically.

**Lemma 2.** Suppose P'(1) ≥ 1. If (l, r) is the maximal candidate of P', then (l+1, r) is the maximal candidate of P.

*Proof.* It suffices to prove (A) and (B).

**(A) Every candidate (j+q, r) of P, P(j) = qN(j) + r, has a candidate (l', r') of P' with (l'+1, r') ≥ (j+q, r).**
* j even: use index j-1. By (3) and (a), N'(j-1) = N(j) - d(j), which lies in [1, N(j)], and P'(j-1) = P(j) ≥ qN'(j-1) + r. Apply (D).
* j ≥ 3 odd, d(j-1) = 0: N'(j-1) = N(j), P'(j-1) = P(j); the same.
* j odd, with j = 1 or d(j-1) > 0, and q ≥ 1: use index j. P(j+1) = P(j) - N(j) = (q-1)N(j) + r > 0, so run j+1 exists; N'(j) = N(j+1) - d(j+1) is in [1, N(j)] by (c), and P'(j) = P(j+1) ≥ (q-1)N'(j) + r. (D) gives a candidate ≥ (j+q-1, r).
* The same with q = 0: P(j) = r ≤ N(j) gives P(j+1) = 0. If j = 1, then P'(1) = P(2) + d(1) = 0, excluded. If j ≥ 3, use index j-1: P'(j-1) = P(j) + d(j-1) ≥ r, giving a candidate ≥ (j-1, r).

**(B) Every candidate (j+q, r) of P', P'(j) = qN'(j) + r, r ≤ N'(j), has a candidate of P that is ≥ (j+q+1, r).**
* d(j) = d(j+1) = 0: index j+1 of P has the same N and P values.
* d(j+1) > 0: j+1 is even and d(j) = 0. Put c = N'(j) = N(j+1) - d(j+1); c ≥ N(j) by (b). Choose p in [1, j] with N(p) minimal, so N(p) ≤ N(j) ≤ c. Then P(p) = N(p) + ... + N(j) + P(j+1) ≥ (j+1-p)N(p) + qc + r ≥ (j+1-p+q)N(p) + r. Apply (D) to p.
* d(j) > 0: j is even, d(j+1) = 0, N'(j) = N(j+1) + d(j).
  * q ≥ 1: P(j+1) = P'(j) - d(j) = qN(j+1) + (q-1)d(j) + r ≥ qN(j+1) + r. Here N(j+1) ≥ 1, since otherwise P(j+1) = 0, contradicting r ≥ 1. Apply (D) to j+1.
  * q = 0: P(j+1) + d(j) = r. Choose p in [1, j-1] with N(p) minimal. By (b), N(j) - d(j) ≥ N(j-1) ≥ N(p), so P(j) = (N(j) - d(j)) + r ≥ N(p) + r and P(p) ≥ (j-p)N(p) + P(j) ≥ (j-p+1)N(p) + r. Apply (D) to p.

By (A) all candidates of P are ≤ (l+1, r); by (B) one is ≥ (l+1, r). ∎

### 3. Conclusion

Take t = 2N-1, the largest part, at the top level. No part exceeds t, so b_t ≤ 1 at all times; there is only run 1, and no time in it is idle. Its length is the final queue content, N(1) = f_t(λ) = r. Hence P(1) = N(1) = r and the only candidate is (1, r).

Apply Lemma 2 for t = 2N-3, 2N-5, ..., 1 (N-1 times). The hypothesis P'(1) ≥ 1 holds because P' has a candidate. So the maximal candidate at level t = 1, i.e. for π, is (N, r). ∎

## Verification

* `solution.lean`: complete formal proof. `Statement` uses the literal definitions (blocks by recursion, τ, φ, ℓ_h as the least length of a padded lecture hall partition, position by conditions (a), (b), (c)) and `Nat.Partition.odds`. `main` also gives the distinctness of the parts of φ(λ) and 2ℓ_h(φ(λ)) = largest part + 1. The Lean definitions were evaluated on the paper's example λ = (9^3, 7, 3^2, 1^4); they give the sequence s(λ) printed in the paper, and b_o = 11 for its 11-weight example.
* `check.py`: tests the theorem (with the paper's inverse map) and Lemma 2 for all π with π_1 ≤ 17 and 20000 random larger ones, 151071 cases in total, without failure.

## Remaining uncertainty

* None known about the proof.
* Priority: the paper, the lookup tool (GitHub and local tracker copies) and web searches show no earlier proof. Zenodo, the Palomar registry, Semantic Scholar and the arXiv site could not be searched.

## Correction (December 25, 2026): not first

Proof posted on MathDB on 20 August 2026 by S. Patel, a short corollary of Theorems 4.2 and 7.6 of the source paper: https://mathdb.com/p/o0152d21beb1/lecture-hall-position-conjecture-for-the-euler-partition-bij

Our work was found independently and is checked in Lean, but it is not the first.

## References

1. A.Y.Z. Wang, L. Zhang, *Euler's partition theorem and lecture hall partition theorem*, arXiv:2607.16690.
2. M. Bousquet-Mélou, K. Eriksson, *Lecture hall partitions*, Ramanujan J. 1 (1997), 101-110 (cited from the paper).
