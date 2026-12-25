# arXiv:2610.35502, Problem 5.5 (iterated grids): Favard length upper bound uniform in K

**Verdict: no progress.** No proof and no counterexample. Below: the checked statement, the prior-art search, and an analysis of why the standard tool (Tao's quantitative Besicovitch theorem) does not give a bound that is uniform in K.

## Statement (checked against the survey text, Section 5 "Iterated grids")
For an integer k >= 2, G(k) = union over 0 <= i,j <= k-1 of [0,k^{-2}]^2 + (i/k, j/k). For K = (k_j) with k_j >= 2, G_0(K) = [0,1]^2. G_{j+1}(K) is obtained by putting a copy of G(k_{j+1}), scaled by (k_1...k_j)^{-2}, into each of the (k_1...k_j)^2 squares of G_j(K). Fav = average length of the orthogonal projections.
The survey says: H^1(G(K)) ~ 1; G(K) is purely unrectifiable; gamma(G_n(K)) ~ n^{-1/2}; Fav(G_n(K)) >~ 1/n.
"Problem 5.5. Is it possible to estimate from above Fav(G_n(K)) in terms of n?" The authors know of no upper bound that holds for all K at once. Bounds that depend on K exist: (2.21) when k_j = K is constant, and [Dąb24, Cor. 1.13] when 2 <= k_j <= K. A K-independent bound would be interesting even when k_j is constant.
Precise reading: does there exist f(n) -> 0 with sup_K Fav(G_n(K)) <= f(n)? The brief's reading is accurate.

## Prior art
- cloud/prior.py: no tracker or repository names the paper. The GitHub issue searches failed because of rate limits. Zenodo, Palomar and Semantic Scholar are blocked here, so they were **not searched**.
- Three web searches found no solution. Nearby work I looked at:
  - arXiv:2610.22908 (Jia, Mangiapanello, Marshall, Risner): I read the abstract and table of contents. It covers specific self-similar sets, not uniformity in K.
  - arXiv:2512.17753 (Chang, Shmerkin, Suomala): random grid fractals; seen as a search extract only.
  - arXiv:2509.02882 (Marshall): seen as a search extract only.
- No settlement found. Because of the blocked sources, this is not a complete search.

## Analysis (observations, not claimed theorems)
1. **Tao's quantitative Besicovitch theorem is not scale-invariant.** Source: arXiv:0706.2646, Thm 1.13; I checked condition (10) on the PDF page. The condition reads R_E(r_{n+1,+}, r_{n,-}, 1/r_{n,-}) <= N^{-1/100}, so the Lipschitz constant is 1/r_{n,-}.
   - For E = boundary of G_n(K), the content bound (8) holds at r = s_j = (k_1...k_j)^{-2}. It fails at intermediate scales in [s_j/k_{j+1}, s_j], where the content is about k_{j+1}.
   - So the second scale must be <= s_1 = k_1^{-2}, which forces M >= k_1^2.
   - The unrectifiability depth needed for that M grows with k_1. Tao's theorem therefore gives only K-dependent bounds. This is consistent with the survey's remark.
2. **The two-projection route needs log-scales that double.** Tao's Thm 1.17 is applied with the coordinate projections. Both are the Cantor set C(K), with m(N_r(C_l)) ~ s_l^{1/2} at r = s_l, so successive scales need r_{i+1} <~ r_i^2.
   - Write a_m = 2 log k_m. A block of levels admits N good scales iff it splits into consecutive segments S_1, ..., S_N in which each segment sum is >= (sum of all earlier segments) + O(1).
   - For nondecreasing K, doubling segment lengths gives N ~ log(block length).
   - For doubly-exponentially decreasing K, e.g. a_m = 2^{L-m} (k_1 = e^{2^{L-2}}, ..., k_L ~ e^{1/2}), the tail after any term sums to less than that term. So every starting point admits only N = 1 within the block. Such families (huge k followed by rapidly smaller k) are the natural test case for any uniform argument.
3. **Compactness in K ∈ (N ∪ {∞})^N fails as a direct argument.** As k -> ∞, the projections of the k^2 sub-squares in direction t are governed by the three-gap structure of {jt}, j < k. They have no limit for fixed t, so a limiting object exists at best after averaging over t, and it must be coupled across levels that share the same t.

## Computation
- `dec.py` (based on the point-tracking code in work/p05/scratch/c013/grid.py) tests the decreasing families above. It could not be run: no compute slot was free within 5 minutes. **No new numerical evidence.**
- The earlier scratch data (values 0.17 to 0.29 at n = 24, decreasing in n) remains the only evidence, and it is only evidence.

## What remains
A uniform bound, or a counterexample family, is open. Two possible next steps:
- A scale-invariant version of Tao's Thm 1.13, with M bounded instead of 1/r_{n,-}, would very likely settle at least nondecreasing K, including constant K uniformly in K. This needs an actual proof.
- Numerics on the decreasing family of item 2.
