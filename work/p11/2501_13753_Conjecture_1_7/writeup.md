# Conjecture 1.7 of Qu–Zang on hooks in 2-regular partitions is false

**Source.** W. Qu, W. J. T. Zang, *On the hook length biases of the 2- and 3-regular partitions*, arXiv:2501.13753v1, Conjecture 1.7.

**Notation.** A partition is t-regular if no part is divisible by t; so 2-regular = all parts odd. `b_{t,i}(n)` is the number of cells of hook length i in the Young diagrams of all t-regular partitions of n. Write b_k(n) = b_{2,k}(n).

**Conjecture 1.7 (as printed).** For even k ≥ 8, b_k(n) ≥ b_{k+1}(n) for all n ≥ 0 with n ≠ k+1.

**Verdict.** False. The smallest counterexample in k is k = 10, n = 13, where b_10(13) = 5 < 6 = b_11(13). The disproof is checked in Lean (`solution.lean`). Beyond this:

1. (Theorem 1) b_k(k+3) = 5 and b_{k+1}(k+3) = k/2 + 1 for every even k ≥ 4. So the conjecture fails for **every** even k ≥ 10, at n = k+3.
2. (Theorem 2) For every fixed odd s, n = k+s is an exception for all large even k. So the number of exceptions is unbounded as k grows.
3. (Theorem 3) For every even k ≥ 2, b_k(n) > b_{k+1}(n) for all sufficiently large n. For every odd k ≥ 1, b_k(n) < b_{k+1}(n) for all sufficiently large n (the paper's Theorem 1.4 gives infinitely many n, for odd k ≥ 3).
4. (Theorem 4, computer-assisted) The complete exception sets for even k from 4 to 22. In particular the conjecture is true for k = 8.

Only the disproof (k = 10, n = 13) is formalised. Theorems 1–3 are proved on paper below; Theorem 4 relies on an exact integer computation.

The paper says that 8 ≤ k ≤ 20, n ≤ 10000 were checked. That is not compatible with the values here. Our definitions reproduce the paper's own values b_3(82) = 515393 and b_4(82) = 515487, so this is not a difference of convention.

## The counterexample

There are 18 partitions of 13 into odd parts. The cells (row, column) of hook length 10 and 11 are:

- 10: (13) at (1,4); (11,1,1) at (1,2); (3,3,1^7) at (2,1); (3,1^10) at (2,1); (1^13) at (4,1). Total 5.
- 11: (13) at (1,3); (9,3,1) at (1,1); (7,3,1^3) at (1,1); (5,3,1^5) at (1,1); (3,3,1^7) at (1,1); (1^13) at (3,1). Total 6.

`brute.py` recomputes the totals.

## Generating function

Let P(q) = 1/(q;q²)_∞, and let [ ] be Gaussian binomials in q². For a cell in row i, column j with arm a and leg l, let m = j+a be its row length (odd), r the least odd number ≥ j, and c the number of odd integers in [j,m], so m = r+2c−2. The l rows below that reach column j have lengths among these c odd numbers; the rows above have length ≥ m; the remaining rows have length < j. Hence

F_K := Σ_n b_K(n) qⁿ / P = Σ q^{r(l+1)+2c−2} (q^r;q²)_{c−1} [l+c−1, c−1],   (1)

summed over a+l+1 = K, a,l ≥ 0, c = ⌊a/2⌋+1, and odd r, with r ≥ 1 if a = 2c−2 is even (j = r) and r ≥ 3 if a = 2c−1 is odd (j = r−1).

(1) agrees with direct enumeration for K ≤ 30, n ≤ 40 (`check_gf.py`).

After multiplying by P, each term is q^{offset} [l+c−1,c−1] / ∏(1−q^i) over odd i outside [r, r+2c−4], so it has nonnegative coefficients. Its offset is

- a even: K + (r−1)(l+1);
- a odd: K − 1 + (r−1)(l+1), with r ≥ 3.

## Theorem 1. For even k ≥ 4: b_k(k+3) = 5 and b_{k+1}(k+3) = k/2+1.

*b_k(k+3).* Here a and l have opposite parity.

- r = 1, a = 2A even, l = k−1−2A odd: we need the coefficient of q³ in [l+A,A]/(q^{2A+1};q²)_∞. For A = 0 it is the number of odd partitions of 3, which is 2. For A = 1 it is 1 (the part 3; the product with q² would need a part 1). For A ≥ 2 it is 0, since an odd exponent needs a part ≥ 5.
- a even, r ≥ 3: l ≥ 1, so the extra offset (r−1)(l+1) is ≥ 4. No contribution.
- a odd, l even, extra offset (r−1)(l+1)−1 ≤ 3: only l = 0, r = 3 or 5. For l = 0, c = k/2 ≥ 2. For r = 3 the extra offset is 1, and we need the coefficient of q² in 1/∏(1−q^i) over odd i outside [3, 2c−1]; this is 1. For r = 5 the extra offset is 3, contribution 1.

Total 2+1+1+1 = 5.

*b_{k+1}(k+3).* Here a and l have the same parity.

- r = 1, a = 2A, l = k−2A, 0 ≤ A ≤ k/2: we need the coefficient of q² in [l+A,A]/(q^{2A+1};q²)_∞. It is 1 for A = 0, 1 for 1 ≤ A ≤ k/2−1 (from the Gaussian binomial), and 0 for A = k/2 (l = 0). Sum k/2.
- a even, r ≥ 3, (r−1)(l+1) ≤ 2: only r = 3, l = 0, contribution 1.
- a odd: l is odd, so l ≥ 1 and the extra offset is ≥ 3. No contribution.

Total k/2+1. ∎

Since k/2+1 > 5 exactly when k ≥ 10, the conjecture fails at n = k+3 for every even k ≥ 10.

## Theorem 2. For each odd s ≥ 1 there is k_s such that b_k(k+s) < b_{k+1}(k+s) for all even k ≥ k_s.

*b_k(k+s) is bounded in k.* For r = 1, a = 2A and s is odd, so an odd part ≥ 2A+1 is needed from the second factor. Hence 2A+1 ≤ s, which leaves at most (s+1)/2 values of A. For r ≥ 3 the condition (r−1)(l+1) ≤ s+1 leaves finitely many pairs (r,l), independently of k, and k and l determine a. In every case the contribution is at most the coefficient of q^e, for some e ≤ s, in P(q)/(q²;q²)_∞, because [l+c−1,c−1] is dominated coefficientwise by 1/(q²;q²)_∞. So the sum is bounded by a constant C_s.

*b_{k+1}(k+s) is unbounded.* Write s−1 = 2u. Take r = 1, a = 2A, l = k−2A with u ≤ A and l ≥ u. The coefficient of q^{2u} in [l+A,A] is then p(u) ≥ 1, and 1/(q^{2A+1};q²)_∞ has constant term 1. This gives at least k/2 − 3u/2 − 1 terms, each at least 1, and all other terms are nonnegative. ∎

Hence for any t, all of n = k+1, k+3, …, k+2t+1 are exceptions once k is large and even.

## Theorem 3. b_k(n) − b_{k+1}(n) tends to +∞ for even k ≥ 2 and to −∞ for odd k ≥ 1.

Expand (q^r;q²)_{c−1} = Σ_i (−1)^i q^{i(i−1)} [c−1,i] q^{ri} in (1) and sum over r. This writes F_K as a finite integer combination of terms q^e/(1−q^{2s}). So the coefficients d(m) of F_k − F_{k+1} are periodic for large m. Let δ be their mean over a period.

*The mean.* A term q^e/(1−q^{2s}) has mean 1/(2s), with s = l+1+i. So a pair (a,l) contributes

½ C(l+c−1,c−1) Σ_i (−1)^i C(c−1,i)/(l+1+i) = ½ C(l+c−1,c−1) · l!(c−1)!/(l+c)! = 1/(2(l+c)).

As l+c = K−c+1 for a even and K−c for a odd, F_K has mean S_K/2, where

S_{2m} = 2(H_{2m}−H_m) + 1/(2m),  S_{2m+1} = 2(H_{2m}−H_m) + 1/(2m+1),

and H is the harmonic number. Therefore S_{2m} − S_{2m+1} = 1/(2m) − 1/(2m+1) > 0. Also S_{2m+2} − S_{2m+1} = 1/(2m+1) − 1/(2m+2) > 0. So δ > 0 for k even and δ < 0 for k odd; in both cases |δ| = 1/(2k(k+1)).

*Transfer to n.* Let Q(n) = [qⁿ]P, the number of partitions of n into distinct parts. It is nondecreasing (add 1 to the largest part, for n ≥ 1; Q(0)=Q(1)=1). Let E(m) = Σ_{i≤m}(d(i)−δ); it is bounded, |E| ≤ B, since d is eventually periodic with mean δ. Summation by parts gives

b_k(n) − b_{k+1}(n) = Σ_m d(m)Q(n−m) = δ Σ_{j≤n} Q(j) + Σ_{m≤n} E(m)(Q(n−m) − Q(n−m−1)), with Q(−1) = 0.

The last sum is at most B·Q(n) in absolute value. Since Q(n) ~ e^{π√(n/3)}/(4·3^{1/4}n^{3/4}), we have Q(n−1)/Q(n) → 1, so Q(n)/Σ_{j≤n}Q(j) → 0. The δ-term dominates. ∎

## Theorem 4 (computer-assisted). Exact exception sets

For the following k, the set of **all** n ≥ 0 with b_k(n) < b_{k+1}(n) is

| k | exceptions |
|---|---|
| 4 | 5 |
| 6 | 7 |
| 8 | 9 |
| 10 | 11, 13, 15 |
| 12 | 13, 15, 17, 19 |
| 14 | 15, 17, …, 23 |
| 16 | 17, 19, …, 29 |
| 18 | 19, 21, …, 33 |
| 20 | 21, 23, …, 39 |
| 22 | 23, 25, …, 43 |

(the dots run over odd numbers). The rows k = 4, 6 reprove Theorems 1.5 and 1.6 of the paper.

*Method (`certify.py`, exact integer arithmetic; output in `certify.log`).* Let D(n) = b_k(n) − b_{k+1}(n), and let H_j(n) be the coefficient of qⁿ in (F_k−F_{k+1})/∏_{i≤j}(1−q^{2i−1}). Then H_j(n) = D(n) for n ≤ 2j, and

H_j(n) = H_{j−1}(n) + H_j(n−(2j−1)).   (2)

(i) H_1(m) is a sum of linear-plus-periodic functions, one for each modulus 2s. Adding the minimum of each periodic part gives H_1(m) ≥ δm + low for m at least the largest e. So H_1 ≥ 0 beyond an explicit N. Computing H_1 up to N gives W_1 with H_1 ≥ 0 on [W_1,∞).

(ii) If H_{j−1} ≥ 0 on [W,∞), and H_j ≥ 0 on [W',W+2j−1) with W' ≤ W, then H_j ≥ 0 on [W',∞) by (2) and induction. The same argument shows that if H_J ≥ T on [2J+1, max(W,2J+1)+2J−1), then H_J ≥ T on [2J+1,∞) for T ≥ 0. (Large values are capped at 2^36; by (2) the capped arrays remain lower bounds for H_j, which is all that is used.)

(iii) Let X be the set of n ≤ 400 with D(n) < 0, computed exactly, and T = Σ_{x∈X}|D(x)|. Suppose max X ≤ 2J ≤ 399 and H_J(n) ≥ T for all n ≥ 2J+1. Then D(n) ≥ 0 for every n not in X. To see this, prove H_j(n) ≥ 0 for all j ≥ J and n ∉ X by induction on n. For n ≤ 2J, H_j(n) = D(n) ≥ 0. For n > 2J, unrolling (2) gives

H_j(n) = H_J(n) + Σ_{i=J+1}^{j} H_i(n−(2i−1)).

The arguments x = n−(2i−1) are distinct and smaller than n. Terms with x ∉ X are ≥ 0 by induction (or 0 if x < 0). Terms with x ∈ X have x ≤ 2J, so they equal D(x), and together they are ≥ −T. So H_j(n) ≥ T − T = 0. Taking j large gives D(n) ≥ 0.

As an independent check, `check_gf.py` finds the same sets for 8 ≤ k ≤ 20 and n ≤ 1500 with unbounded integers, and `brute.py` finds the same sets by enumeration for n ≤ 46.

## A corrected statement (open)

For each even k ≥ 8 the exceptions appear to be exactly the odd n in an interval [k+1, M_k]. Theorem 3 shows that the exceptions form a finite set and Theorem 2 that M_k − k → ∞; Theorem 4 confirms the shape for k ≤ 22. The interval shape for general k is not proved here.

## Lean

`solution.lean` defines regular partitions, Young diagrams (Mathlib's `YoungDiagram`), hook lengths and b_{t,i}(n), states Conjecture 1.7 as `Swarm.Statement`, and proves `¬ Statement` from b_10(13) = 5 and b_11(13) = 6. Checker id: `own_arXiv_2501_13753_Conjecture_1_7_1f447afc`.

## Prior art and what was not checked

Tracker and GitHub repository searches and several web searches found no earlier disproof. The GitHub issue search for the arXiv number was rate-limited in our run. Zenodo, the Palomar registry, Semantic Scholar and publisher pages could not be opened. Only arXiv v1 was read; a journal version may differ.

## References

- W. Qu, W. J. T. Zang, arXiv:2501.13753v1.
- G. Singh, R. Barman, *Hook length biases in ordinary and t-regular partitions*, J. Number Theory 264 (2024), 41–58 (source of the original conjecture; cited through Qu–Zang).
