# The dual DP color function of K_n at even fold number

**Source.** J. A. Mudrock, G. Sharbel, *On Polynomial Representations of Dual DP Color Functions*, arXiv:2407.04807, Question 4 (published in Discussiones Mathematicae Graph Theory).

**Question 4.** Let n in N, G = K_n, let sigma be identically -1 on E(G), and SG = (G, sigma). Is it the case that P\*_DP(K_n, 2l) = P_SG(2l) for each l in N?

P\*_DP(G, m) is the maximum number of proper colourings over all full m-fold covers of G. P_SG(2l) is the number of maps f from the vertices to {-l,...,-1,1,...,l} with f(u) != -f(v) for all distinct u, v. The paper proves n <= 4.

**Verdict.** Yes, for all n >= 1 and l >= 1. The proof is complete below and is formalised in `solution.lean`.

## Setting

Let m = 2l and let C be a set of m colours. A full m-fold cover of K_n amounts to permutations s_ij of C (i < j). A colouring is a map f with f(j) != s_ij(f(i)) for all i < j.

More generally, delete a set D_i of colours at each vertex i. Let Q(s, D) be the number of colourings f with f(i) not in D_i for all i.

**The bound Psi.** For a = (a_1,...,a_n) with nonnegative integer entries, put Psi_0 = 1 and

Psi_n(a_1, a_2, ..., a_n) = sum over s = 0, ..., m - a_1 - 1 of Psi_{n-1}(b_s(a_2), ..., b_s(a_n)),

where b_s(x) = x + 1 if x <= s and b_s(x) = x if x > s. The sum is empty if a_1 >= m.

## Step 1: Psi_n is nonincreasing and supermodular

Supermodular means Psi(a) + Psi(b) <= Psi(max(a,b)) + Psi(min(a,b)), with max and min taken entrywise. Use induction on n. Clearly Psi >= 0.

The map b_s is nondecreasing. So it commutes with max and min, and G_s(a') = Psi_{n-1}(b_s(a')) is nonincreasing and supermodular by induction, where a' = (a_2,...,a_n).

*Monotonicity.* Raising a_1 removes nonnegative terms; raising the other entries lowers every G_s.

*Supermodularity.* Let a_1 <= b_1 without loss of generality. Then max(a,b) has first entry b_1 and min(a,b) has first entry a_1. For s < m - b_1 use G_s(a') + G_s(b') <= G_s(max(a',b')) + G_s(min(a',b')). For the remaining s < m - a_1 use G_s(a') <= G_s(min(a',b')). Add these up.

## Step 2: a rearrangement inequality

**Lemma.** Let h be a nonincreasing supermodular function on the subsets of a finite set I, and let a_j >= 0 be integers for j in I. Let S be a set with b elements and J(x), x in S, subsets of I such that every j lies in at least b - a_j of the sets J(x). Then

sum over x in S of h(J(x)) <= sum over s = 0,...,b-1 of h({j : a_j <= s}).

*Proof.* Order I so that a_j is nondecreasing, and let w_j be the increment of h when j is added to the set of its predecessors. Then w_j <= 0. Let L(J) = h(empty) + sum over j in J of w_j. Then L = h on every set {j : a_j <= s}, because these are initial segments. Also h <= L everywhere: if j is the last element of J and T is the set of predecessors of j, supermodularity for J and T gives h(J) <= h(J minus j) + h(T plus j) - h(T) = h(J minus j) + w_j; now use induction. Hence

sum_x h(J(x)) <= b h(empty) + sum_j w_j #{x : j in J(x)} <= b h(empty) + sum_j w_j max(0, b - a_j),

since w_j <= 0. As max(0, b - a_j) = #{s < b : a_j <= s}, the right side is the sum over s < b of L({j : a_j <= s}), which is the claimed bound. QED

## Step 3: Q(s, D) <= Psi_n(|D_1|, ..., |D_n|) for every cover

Induction on n. Fix f(1) = x, a colour not in D_1. The remaining vertices are then coloured in the restricted cover with deleted sets D_j together with s_1j(x). So Q(s, D) is the sum of these counts over the b = m - |D_1| colours x outside D_1.

Put a_j = |D_j| and J(x) = {j >= 2 : s_1j(x) not in D_j}. By induction the count for x is at most h(J(x)), where h(J) = Psi_{n-1}(a' + 1_J). By Step 1, h is nonincreasing and supermodular. For given j, at most a_j colours x satisfy s_1j(x) in D_j, so j lies in at least b - a_j of the sets J(x). The lemma gives

Q(s, D) <= sum over s < b of h({j : a_j <= s}) = Psi_n(|D_1|, ..., |D_n|).

## Step 4: equality for the involution cover

Let t be a fixed-point-free involution of C and let all s_ij = t. **Claim.** If E is a set of k colours with E and t(E) disjoint, and D_i = E for all i, then Q = Psi_n(k, ..., k).

Induction on n. Choose x outside E for the first vertex.

- If t(x) is in E, nothing new is deleted. There are k such x, since t(E) is disjoint from E.
- Otherwise E is replaced by E' = E plus t(x). It has k+1 elements and is again disjoint from t(E'), since x is not in E and t(x) != x. There are m - 2k such x.

By induction Q = k Psi_{n-1}(k,...,k) + (m - 2k) Psi_{n-1}(k+1,...,k+1). In the definition of Psi_n(k,...,k) the k terms with s < k are Psi_{n-1}(k,...,k), and the m - 2k terms with k <= s < m - k are Psi_{n-1}(k+1,...,k+1). Here 2k <= m because E and t(E) are disjoint. The two sums agree.

## Conclusion

With all D_i empty, Steps 3 and 4 give: every full 2l-fold cover of K_n has at most Psi_n(0,...,0) colourings, and the cover with all s_ij = t has exactly that many. Taking C = {-l,...,-1,1,...,l} and t(x) = -x, this number is P_SG(2l). Hence P\*_DP(K_n, 2l) = P_SG(2l) for all n, l >= 1. QED

**Remarks.** The parity of m is used only in Step 4 (existence of t). Steps 1 to 3 give P\*_DP(K_n, m) <= Psi_n(0,...,0) for every m. For odd m this bound need not be attained: for n = 4, m = 5 it is 185, while the paper's Theorem 3 gives 182. No uniqueness of the extremal cover is claimed.

## Checks

`verify.py` checks: Psi_n(0,...,0) = P_SG(m) for n <= 8 and even m <= 12; monotonicity and supermodularity of Psi for n <= 4, m <= 5; the exact maximum over all covers for (n,m) = (3,2), (4,2), (5,2), (3,3), (4,3), (3,4), (4,4) (values 2, 2, 2, 9, 12, 28, 60); and the inequality of Step 3 on 20000 random covers with random deleted sets.

## The Lean statement

`DPCover`, `IsFold`, `IsFull`, `IsColoring`, `dualDP` transcribe the paper's definitions; they and the translation of covers into permutations are taken from this project's file for Question 5 of the same paper. `signedColors` and `signedCount` transcribe the paper's proper lambda-colourings of a signed graph, for any signature and any lambda. `dualDP` is a supremum of a set of natural numbers; the proof shows that the set is bounded and that the value is attained, so it is a maximum.

## What remains uncertain

Prior art: web searches (extracts only) and the project's GitHub and tracker lookup found no earlier answer; one of the GitHub queries was rate-limited. Zenodo, the Palomar registry and Semantic Scholar's citation index could not be reached from this machine and were not searched. Only the arXiv version of the source was read, not the journal version.

## Correction (December 25, 2026): not first

Proof (with a Lean version) in the repository blakestone-x/math, 23 December 2026, by AI agents: https://github.com/blakestone-x/math/tree/main/Graph-Coloring/Dual-DP-Complete-All-Even-Palettes-0025 . It goes further than ours and gives a closed formula.

Our work was found independently and is checked in Lean, but it is not the first.

## References

- J. A. Mudrock, G. Sharbel, arXiv:2407.04807 (introduction, definitions, Questions 4 and 5 read; its proof of Theorem 3 is not used).
