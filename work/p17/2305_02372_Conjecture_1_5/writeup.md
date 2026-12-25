# Conjecture 1.5 of arXiv:2305.02372 is true

**Source.** J. Gomez, H. Martinez, M. Roychowdhury, A. Salazar, D. Vallez, *Quantization for a set of
discrete distributions on the set of natural numbers*, arXiv:2305.02372, Conjecture 1.5.

**Statement.** Let k >= 2, let (p_1,...,p_{k-1}) be a permutation of {1/2,...,1/2^{k-1}} and
P = sum_{j<k} p_j delta_j + sum_{j>=k} 2^{-j} delta_j. For finite nonempty A in R put
V(A) = int min_{a in A} (x-a)^2 dP. An optimal set of n-means minimises V among sets with 1 to n points
(such a set exists and has exactly n points). If n >= k+2 and {a_1<...<a_n} is an optimal set of n-means,
then a_i = i for 1 <= i <= n-3.

**Verdict.** Proved; the proof is formalised in Lean 4 (`solution.lean`).

## Proof

Write q_j for the mass of j >= 1, m = n-2 >= k, and let A be optimal.

**0. Masses.** For 1 <= j <= m, q_j = 2^{-e} with e <= m, and distinct j have distinct masses (the p_j are
a permutation of 2^{-1},...,2^{-(k-1)}, and q_j = 2^{-j} for j >= k).

**1. Upper bound.** V(A) <= 2^{1-m}/3. Use B = {1,...,m, m+4/3, m+4} (n points). The points 1..m cost 0.
Sending m+1, m+2 to m+4/3 costs 2^{-m}(1/2*1/9 + 1/4*4/9) = 2^{-m}/6, and sending j >= m+3 to m+4 costs
2^{-m-3} sum_{i>=0} (i-1)^2/2^i = 2^{-m-3}*4 = 2^{-m}/2. The sum is 2^{-m}*2/3.

**2. No i with 1 <= i, i+1 <= m has a point a of A nearest to both i and i+1.** Let the masses be 2^{-e},
2^{-f}, e != f, both e,f <= m. One mass is >= 2w and the other >= w, where w = 2^{-m}. With x = i-a, the
two errors add up to at least w*min(2x^2+(x+1)^2, x^2+2(x+1)^2) >= 2w/3, because
2x^2+(x+1)^2-2/3 = (3x+1)^2/3 and x^2+2(x+1)^2-2/3 = (3x+2)^2/3. As A is finite, some integer t > m is not
in A and adds a strictly positive error. So V(A) > 2w/3, contradicting step 1.

**3. Exchange.** Let a in A, and let t >= 1 be an integer not in A. If a is not a nearest point of A for any
integer j >= 1, j != t, then A' = (A \ {a}) + {t} has at most n points, error no larger at each j != t, and
error 0 < dist(t,A)^2 at t. V is finite, so V(A') < V(A), a contradiction. Hence this never happens.

**4. {1,...,m-1} is contained in A.** Suppose 1 <= i <= m-1 and i is not in A; let a be nearest to i. By
step 3 (t = i), a is nearest to some integer j >= 1, j != i. The set of x for which a is nearest is an
interval, so a is nearest to i and i+1 (if j > i) or to j and j+1 <= i (if j < i). Step 2 excludes both.

**5. Every a in A with a <= m-1 is one of 1,...,m-1.** Otherwise a < 1, or r < a < r+1 with r, r+1 both in
{1,...,m-1}. In the first case 1 (in A by step 4) is strictly closer than a to every integer j >= 1. In the
second r is strictly closer to every j <= r and r+1 to every j >= r+1. So a is nearest to no positive
integer, and step 3 with any positive integer t outside A gives a contradiction.

**6.** So the elements of A that are <= m-1 = n-3 are exactly 1,...,n-3; that is, a_i = i for i <= n-3. QED

With Theorem 1.3 of the paper (whose proof is the paper's; not formalised here), the results that the paper
states conditionally on Conjecture 1.5 become unconditional.

## Checks

* `solution.lean` contains statement and proof. The distortion is a Lebesgue integral with values in
  [0,oo], so no integrability convention is involved. The hypothesis is an increasing a : Fin n -> R whose
  range is optimal.
* `check.py`, an exact dynamic programme over interval partitions (last cell starting at most at n+5), run
  for all permutations with 2 <= k <= 6 and n = k+2, k+3, k+4: in all 459 cases the minimum is 2^{3-n}/3
  and exactly two partitions attain it, both starting {1},...,{n-3}, as in Theorem 1.3.

## Prior art and uncertainty

No later proof was found by web searches or in the related papers arXiv:2008.03255 and arXiv:2507.07923
(searched by keyword, not read in full). GitHub was only partly searched because of rate limits. Zenodo,
Semantic Scholar and the Palomar registry could not be opened. Novelty is therefore not certain.

## References

* arXiv:2305.02372 (source); arXiv:2008.03255 (the case p_j = 2^{-j}); arXiv:2507.07923 (constrained version).
