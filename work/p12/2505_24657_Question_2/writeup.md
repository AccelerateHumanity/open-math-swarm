# Strong transitivity does not imply syndetical transitivity for non-autonomous systems

**Source.** H. Zeng, *A note on multi-transitivity in non-autonomous discrete systems*, arXiv:2505.24657v1, Section 4, Question 2:
"For an autonomous discrete dynamical system, authors have proved that strong transitivity implies syndetical transitivity [22]. Does the result hold for a non-autonomous discrete dynamical systems?"

**Verdict.** No. The counterexamples are elementary. We add a positive theorem: on spaces without isolated points, collective convergence of the tails restores the implication.
Everything marked (Lean) is proved in `solution.lean`.

## Setting

X is a compact metric space, f_n : X → X (n ≥ 1) are continuous, f_i^n = f_{i+n-1}∘…∘f_i, and F_n := f_1^n, F_0 = id.

- *Strongly transitive*: for every nonempty open U there is M ≥ 1 with ⋃_{i=1}^M F_i(U) = X.
- *Syndetically transitive*: for all nonempty open U, V the set N(U,V) = {n ≥ 1 : F_n(U) ∩ V ≠ ∅} is syndetic, i.e. there is M ≥ 1 such that {i,…,i+M} meets it for every i ≥ 1.
- *Collective convergence to f*: for every ε > 0 there is r_0 with sup_x d(f_r^k(x), f^k(x)) < ε for all r ≥ r_0 and all k. (The case k = 1 gives f_n → f uniformly.)

The paper prints "non-empty subsets" in both transitivity definitions; open sets are meant (its Definition 3 and its proofs use open sets). Counterexample A answers either reading, since every subset of a discrete space is open.

## Counterexample A: two points (Lean)

X = {0,1}, f_1 = f_2 = the swap, f_n = id for n ≥ 3. Then F_1 = swap and F_n = id for n ≥ 2.
For nonempty U, F_1(U) ∪ F_2(U) = X, so the system is strongly transitive with M = 2. But N({0},{1}) = {1} is finite, so not syndetic.

All f_n are homeomorphisms, hence surjective and feebly open, and the tails converge collectively to id. So even the paper's strongest standing hypotheses do not give the implication on arbitrary compact metric spaces.

## Counterexample B: the circle, no isolated points (Lean)

X = ℝ/ℤ and f_n(x) = x + 1/n. Then F_n(x) = x + H_n with H_n = 1 + 1/2 + … + 1/n. Each f_n is an isometry and f_n → id uniformly.

*Strongly transitive.* Let U contain the open ε-ball round u, and choose N with 1/(N+1) < ε and M with H_M ≥ H_N + 1. Given x, let t ∈ (H_N, H_N+1] be a lift of x − u, and let i be the least index with t ≤ H_i. Then N < i ≤ M and 0 ≤ H_i − t < 1/i ≤ 1/(N+1) < ε. So u + (t − H_i) ∈ U, and F_i maps it to u + t = x.

*Not syndetically transitive.* Let U and V be the balls of radius 1/8 round 0 and 1/2. If F_n(U) meets V, then ‖H_n − 1/2‖ < 1/4 in ℝ/ℤ. Suppose N(U,V) met every {i,…,i+K}. Take an integer m > H_L with L > 4(K+1), and let i be the least index with H_i ≥ m; then i − 1 ≥ L and H_{i−1} < m. For i ≤ n ≤ i+K we get m ≤ H_n < m + (K+1)/L < m + 1/4, so ‖H_n − 1/2‖ > 1/4 and n ∉ N(U,V), a contradiction. ∎

Hence uniform convergence, even of isometries, does not give the implication on a space without isolated points.

## Positive theorem (Lean: `syndetic_of_collective`)

**Theorem.** Let X be a compact metric space without isolated points, f_n continuous, and suppose the tails converge collectively to the iterates of a map f. If (X, f_{1,∞}) is strongly transitive, then it is syndetically transitive.

Neither surjectivity nor feeble openness of the f_n is assumed.

**Step 1: no F_j is constant on a nonempty open set W.** Suppose F_j(W) = {p} and fix w ∈ W. We show X = {F_i(w) : i ≥ 0}. If x is not in this set, choose an open W' with w ∈ W' ⊂ W and x ∉ F_i(W') for all i < j. By strong transitivity x ∈ F_i(W') for some i, so i ≥ j. But F_i is constant on W', so x = F_i(w), a contradiction. Thus X is countable, and by Baire some singleton is open, contrary to assumption.

**Step 2: late images cover.** *For every nonempty open U and every r there is M with ⋃_{i=r}^M F_i(U) = X.* Fix u ∈ U. By Step 1 the closed sets F_j^{-1}(F_i(u)) have empty interior, so by Baire some v ∈ U lies in none of them: F_i(u) ≠ F_j(v) for all i, j. By continuity there are open U' ∋ u and U'' ∋ v inside U with F_i(U') ∩ F_j(U'') = ∅ for all i, j < r. Let M be the larger of the two strong-transitivity bounds for U' and U''. A point x lies in F_i(U') and in F_j(U'') for some i, j ≤ M. These cannot both be < r, so x is in the image of U under some F_l with r ≤ l ≤ M.

**Step 3: f is continuous and surjective.** It is a uniform limit of continuous maps. Given x and ε, Step 2 with U = X gives x = f_i(z) for some arbitrarily large i, so d(f(z), x) < ε. Since f(X) is closed, x ∈ f(X).

**Step 4.** Let U, V be nonempty open and B(y,ε) ⊂ V. Take r_0 from collective convergence for ε, and M from Step 2 for U and r = r_0. Let n ≥ 1. Choose z with f^n(z) = y, then i with r_0 ≤ i ≤ M and u ∈ U with F_i(u) = z. Then F_{i+n}(u) = f_{i+1}^n(z) is within ε of f^n(z) = y, so i + n ∈ N(U,V) ∩ [n, n+M]. ∎

**Which spaces.** If a strongly transitive system has an isolated point a, then X = ⋃_{i≤M} F_i({a}) is finite. So X is finite or has no isolated points. Under collective convergence the implication therefore can fail only on finite spaces, and Counterexample A shows that it does fail there. (This paragraph is not in the Lean file.)

## A side remark on Theorem 19 of the paper

Theorem 19 says that if each f_i is surjective and f_{1,∞} is strongly transitive, then so is f_{k,∞} for every k ≥ 2. Counterexample A contradicts this as printed: f_{2,∞} = (swap, id, id, …) sends {0} to {1} at every time. In the printed proof, the terms with i < k are dropped from the union when passing to (3.2). (Checked by hand and in `check.py`, not in the Lean file.)

## Verification

- `solution.lean` was accepted by the checker in disproof mode, id `own_arXiv_2505_24657_Question_2_1e76e749`, axioms propext, Classical.choice, Quot.sound. `solution : ¬ Statement` uses Counterexample B. The same file contains `swapSys_strong`, `swapSys_not_syndetic`, `swapSys_collective` and `syndetic_of_collective`.
- `check.py` illustrates both examples numerically. For B the gaps between hitting times up to 2·10^6 grow geometrically, for example (193451, 318948) and (525856, 866991).

## Prior art and what remains uncertain

No earlier answer was found in web searches or in a text search of arXiv:2509.06416 (same author), 2410.13614, 2501.11359 and 2305.15995. Searches of GitHub issues were mostly refused because of rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be reached. Reference [22] was not read; the autonomous case is quoted from the paper. Given how short the counterexamples are, an earlier appearance elsewhere cannot be excluded.

## Correction (December 25, 2026): follows from known results

Examples 3.1 and 3.3 of J. Pi, T. Lu, W. Anwar, Z. Mo, 'Further studies of topological transitivity in non-autonomous discrete dynamical systems', J. Appl. Anal. Comput. 14 (2024), 1508-1521, https://doi.org/10.11948/20230264 , together give a counterexample.

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- H. Zeng, arXiv:2505.24657.
- H. Zeng, *Several stronger forms of transitivity in non-autonomous discrete dynamical systems*, arXiv:2509.06416.
- G. Liu, T. Lu, X. Yang, W. Anwar, *Further discussion about transitivity and mixing of continuous maps on compact metric spaces*, J. Math. Phys. 61 (2020) 112701 (reference [22] of the paper; not read).
