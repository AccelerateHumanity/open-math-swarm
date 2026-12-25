# The counting conjecture for 3-good partitions is false: n = 21 (and every n = 3^t - 6, t >= 3)

**Source.** V. Gurvich, M. Naumova, *Partitioning set [n] = {1,...,n} into subsets of size at most m such that all sums are powers of m*, arXiv:2508.00946v3, abstract and the sentence after Theorem 3.

**Definitions.** A partition of [n] is 3-good if every part has at most 3 elements and its sum is a power of 3 (3^0 = 1 allowed). Theorem 3 of the paper: the 3-good partition is unique for n in Nu = {1,2,3,4} ∪ {3^t-4, 3^t-2, 3^t-1, 3^t, 3^t+1, 3^t+2, 3^t+3, 3^t+5 : t >= 2}, and there are exactly two for n = 3^t-3 (t >= 2) and n = 13.

**Conjecture.** "We conjecture that the number of 3-good partitions is greater than 2 for any other n."

**Verdict.** False. [21] has exactly two 3-good partitions. More generally [3^t - 6] has exactly two for every t >= 3, so there are infinitely many counterexamples.
The failure for n = 21 (at most two partitions) is proved in Lean (`solution.lean`, accepted, id own_arXiv_2508_00946_Conjecture_after_Theor_b390175d). The theorem below, for all t, is proved by hand only.

## Theorem. For t >= 3, [3^t - 6] has exactly two 3-good partitions.

These n are not covered by the exceptions: 3^(t-1) + 5 < 3^t - 6 < 3^t - 4 for t >= 3, and 3^t - 6 is not 13.

*Proof.* Put N = 3^t, n = N - 6, h = (N-1)/2 >= 13. Call 1,...,h low and h+1,...,N-6 high. The high numbers are the N - i with 6 <= i <= h; there are h - 5 of them.

1. *Parts with a high number.* Such a part has sum > N/2 > 3^(t-1) and at most 3(N-6) < 3^(t+1), so its sum is N. It is not a singleton, since N is not in [n]. It does not contain two high numbers, since their sum is at least 2h+3 > N. So the part of N - i consists of N - i and either the low number i, or two distinct low numbers y, z with y + z = i.
2. *The other parts.* They contain only low numbers. The low numbers used in step 1 sum to 6 + 7 + ... + h, so the other parts have total sum 1+2+3+4+5 = 15. Hence their sums are in {1, 3, 9}. Only {1} has sum 1; only {3} and {1,2} have sum 3. So 15 = 9a + 3b + c with b <= 2 and c <= 1. Modulo 3, c = 0; then b <= 2 forces a = 1, b = 2. So {3} and {1,2} are parts, and there is one more part Q with sum 9 and all elements >= 4. Since 4+5+6 > 9, Q = {4,5} or Q = {9}.
3. *Q = {4,5}.* The low numbers left are 6,...,h: exactly h - 5, one for each high number. So all parts with a high number are pairs {N-i, i}. One partition.
4. *Q = {9}.* The low numbers left are {4,...,h} \ {9}: there are h - 4, one more than the number of high numbers. So exactly one high number N - i is in a triple {N-i, y, z}, and the others are in pairs {N-j, j} with j >= 6. The numbers 4 and 5 are left over and are in no pair, so {y,z} = {4,5} and i = 9. The other pairs are then forced. One partition.

Both are 3-good partitions, and they differ:

- A: {1,2}, {3}, {4,5}, and {i, N-i} for 6 <= i <= h;
- B: {1,2}, {3}, {9}, {4,5,N-9}, and {i, N-i} for 6 <= i <= h, i != 9. ∎

For n = 21:

- A: {6,21},{7,20},{8,19},{9,18},{10,17},{11,16},{12,15},{13,14},{4,5},{3},{1,2}
- B: {6,21},{7,20},{8,19},{4,5,18},{10,17},{11,16},{12,15},{13,14},{9},{3},{1,2}

## Computation

`count.cpp` is an exhaustive search that places the largest free element first (`./count 21 21 0 0 p` prints the two partitions). It gives exactly 2 for n = 21, 75, 237, 723. For 1 <= n <= 92, run until 3 partitions are found or the search is exhausted, the n with at most two partitions are exactly those in Theorem 3 together with 21 and 75. For larger n the search is too slow for some values and was not completed.

This contradicts the paper's remark that the conjecture was verified by computer up to n = 844. We have not seen that program and do not know the reason.

**Corrected conjecture (open; checked only for n <= 92).** The number of 3-good partitions of [n] is greater than 2 for every n outside Nu ∪ {13} ∪ {3^t-3 : t >= 2} ∪ {3^t-6 : t >= 3}.

## Lean

`Statement` is the conjecture for all n >= 1, with 3-good partitions as `Finpartition (Finset.Icc 1 n)` and the count as `Set.ncard`. The proof of `¬ Statement` verifies an enumerator (largest element first) and evaluates it at 21 in the kernel. Axioms: propext, Classical.choice, Quot.sound.

## Prior art and what was not checked

The existence conjecture (Conjecture 1 of the paper) is reported by a tracker as proved (Left to Solve, open-math-agents PR 43254); that is a different statement, and we did not open that proof. Web searches and the tracker lookup found no earlier disproof of the counting conjecture. Part of the GitHub search was rate-limited, and Zenodo, Semantic Scholar and the Palomar registry could not be reached, so novelty is not certain.
