# Problem 3.25 of arXiv:2501.13626: negative answer

**Source.** P. Das, A. Ghosh, T. Aziz, *Statistically characterized subgroups related to some non-arithmetic
sequence of integers II (a quest for countable subgroups)*, arXiv:2501.13626v2, Problem 3.25:
"Is t^s_{(d_n)}(T) characterizable whenever (a_n) is not weakly dense dli?"

**Verdict.** No, not always. An explicit arithmetic sequence that is not weakly dense dli has a non-characterizable
t^s_{(d_n)}(T). (For other such sequences the answer is yes: by Corollary 3.18 of the source, the subgroup can be
countable, hence characterizable.) The full argument is checked in Lean: `solution.lean`,
id `own_arXiv_2501_13626_Problem_3_25_29e2844b`, axioms propext, Classical.choice, Quot.sound.

## Definitions
1 = a_0 < a_1 < ..., a_k | a_{k+1}, b_k = a_k/a_{k-1}; (d_n)_{n>=0} is the increasing enumeration of
{r a_k : k >= 0, 1 <= r < b_{k+1}}; d_{n_k} = a_k; L(A) is the union over k in A of [n_{k-1}, n_k - 1].
(a_n) is weakly dense dli if every infinite K contains an infinite A with d(L(A-m)) = 0 for all m >= 0.
H is characterizable if H = {x : u_n x -> 0} for some integers u_n. (The enumeration of d starts at index 0;
this does not affect densities.)

## The sequence
**b_k = k if k >= 2 is a power of 2, and b_k = 2 otherwise.** So a_k >= 2^k, and a_{p+i} >= 2^i a_p.

*Indices.* n_0 = 0 and n_{k+1} = n_k + b_{k+1} - 1. Hence k <= n_k, and by induction n_k <= k + 2*2^{floor(log2 k)} <= 3k.
If n_l <= n < n_{l+1}, then d_n = r a_l with 1 <= r < b_{l+1}; if b_{l+1} = 2 then n = n_l.

**Not weakly dense dli.** Take K = {2^j : j >= 1}, any infinite A in K, and m = 0. For k in A, L(A) contains
[n_{k-1}, n_k - 1], which has k-1 >= k/2 >= n_k/6 elements. So L(A) has upper density at least 1/6.

## Points used
Call k *deep* if k >= 2^j + j, where j = floor(log2 k). Then the b_i with 2^j < i <= k are all 2.
For s: N -> N let **x_s = sum of 1/a_k over deep k with s(floor(log2 k)) = k** (at most one digit per dyadic run).
Let **y = sum of 1/a_k over deep odd k**.

**Lemma 1. x_s is in t^s for every s.** Given M, let n_l <= n < n_{l+1}, d_n = r a_l. Then d_n/a_k is an integer for
k <= l, and d_n/a_k <= a_{l+1}/a_k <= 2^{-(k-l-1)} for k > l. If no selected k lies in (l, l+M], then
||d_n x_s|| <= 2*2^{-M}. Otherwise let k be a selected index in (l, l+M] and j = floor(log2 k). If j <= M, then
n < n_{2^{M+1}}, a bounded range. If j > M, then 2^j < l+1 <= k < 2^{j+1}, so b_{l+1} = 2, n = n_l, and l = s(j) - t with
1 <= t <= M; also 2^j <= l <= n. So at most C_M + (M+1)(log2 N + 1) exceptional n are below N: density zero.

**Lemma 2. y is not in t^s.** Let l be even with 2^j + j <= l and l+1 < 2^{j+1}. Then a_l/a_{l+1} = 1/2 is a term of
a_l y, l+2 is even and contributes nothing, and the terms k >= l+3 add at most 1/8+1/16+... = 1/4. So
||a_l y|| >= 1/4. In the run with exponent j+1 there are 2^j - j - 1 such l, with indices n_l < n_{2^{j+2}} <= 12*2^j.
So {n : ||d_n y|| >= 1/4} has upper density at least 1/12.

**Lemma 3. If u_n x_s -> 0 for every s, then u_n y -> 0.** Fix 0 < delta <= 1/4.

(a) *Uniformity.* s -> x_s is continuous on N^N (a uniformly convergent series, each term depending on one coordinate).
The closed sets F_N = {s : ||u_n x_s|| <= delta/2 for all n >= N} cover the Baire space N^N, so some F_N contains a
basic open set, given by fixing s on coordinates j < J to values s_0. Let s vanish on j < J. The sequences "s_0 below J,
then s" and "s_0 below J, then 0" are in F_N, and the corresponding points differ by x_s. So
||u_n x_s|| <= delta for all n >= N and all s vanishing below J.

(b) *Consequences.* Fix n >= N, w = u_n, theta_k = ||w/a_k||. With one selected index, theta_k <= delta for each
deep k with floor(log2 k) >= J. With m_j = 2^j + j, ||sum over G of w/a_{m_j}|| <= delta for every finite set G of j >= J.
Lift w/a_{m_j} to reals in [-1/2, 1/2]. For the nonnegative lifts, by induction all partial sums are <= delta: the next one is
at most 2 delta <= 1/2, so it equals its norm. Likewise for the negative ones. So the sum of theta_{m_j} over any finite
set of j >= J is <= 2 delta.

(c) *Runs.* Inside a run w/a_k = 2 w/a_{k+1}, and theta <= 1/4 on its deep part, so theta_k = 2 theta_{k+1}. Hence the sum
of theta_k over the deep part of run j is at most 2 theta_{m_j}.

(d) By (b) and (c), the part of y with floor(log2 k) >= J contributes at most 4 delta to ||w y||. The remaining part is a finite sum
of points 1/a_k with k deep, each of the form x_s, so u_n times it tends to 0. Thus limsup ||u_n y|| <= 4 delta for every
delta in (0, 1/4]. QED

## Conclusion
If t^s = {x : u_n x -> 0}, then Lemma 1 gives u_n x_s -> 0 for all s, Lemma 3 gives u_n y -> 0, so y is in t^s,
contradicting Lemma 2. QED

## Checks and uncertainty
- `check.py` compares the n_k formula, the block densities and the behaviour of one x_s and of y for indices up to 1516.
- Prior art: lookup of trackers and GitHub plus web searches found no solution. L. V. H. Le settled the neighbouring
  Problem 3.26 (GitHub linh-math-proofs/das-ghosh-aziz-2501-13626-q326, December 2026); that note says Problem 3.25
  cannot be deduced from countability and does not answer it. Zenodo, the Palomar registry and Semantic Scholar could not be
  opened, one GitHub issue search was rate limited, and the journal version of the source was not accessible.
- Which non weakly dense dli sequences do give a characterizable subgroup is not determined here.

## References
- arXiv:2501.13626 (source; J. Lond. Math. Soc. 112(6), 2025, e70365, as cited in Le's note)
- arXiv:2605.16577 (Das, Ghosh, Aziz, follow-up)
- github.com/linh-math-proofs/das-ghosh-aziz-2501-13626-q326 (Problem 3.26)
