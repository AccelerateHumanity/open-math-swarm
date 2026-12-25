# Conjecture 13 of arXiv:2403.06291 (generalized Ohba numbers of complete bipartite graphs): proof

**Source.** K. Cano, E. Gutknecht, G. Kappaganthula, G. Miller, J. A. Mudrock, E. Thornburgh,
*On the Ohba Number and Generalized Ohba Numbers of Complete Bipartite Graphs*, arXiv:2403.06291v3, Conjecture 13.

**Statement.** For a <= b, tau_s(a,b) is the smallest integer p >= 0 with
chi_l(K_p v K_{a,b}) - chi(K_p v K_{a,b}) <= s. For every integer l >= 1 and s >= 0 (and b >= s+2, implicit in the notation),

    tau_s(s+2,b) = l   iff   C(l+s+1,l)(l+s+1)^(s+1) <= b <= C(l+s+2,l+1)(l+s+2)^(s+1) - 1.

**Verdict.** True. Complete proof below; statement and proof are also accepted by the Lean checker
(`solution.lean`, id `own_arXiv_2403_06291_Conjecture_13_3bfca0b8`, only the axioms propext, Classical.choice, Quot.sound).

**Known before.** The lower bound (Theorem 6), s = 0, and l = 1 are in the paper. New here: the upper bound for all s, l.

## 1. The counting lemma

An *image* of a family of sets is the set of elements of a system of distinct representatives of the family.

**Lemma 1.** Let m >= 1, n >= 0, k >= 1. Let A_1,...,A_m be pairwise disjoint k-sets, C_1,...,C_n arbitrary k-sets,
and R a set with |R| = k - t, 0 <= t <= k. Then (A_1,...,A_m,C_1,...,C_n) has at least k^(m-1) C(t,n+1)
images disjoint from R.

*Proof.* Induction on n, and for fixed n on t.

*n = 0.* The A_i are disjoint, so the images avoiding R number prod |A_i \ R|. Put r_i = |A_i ∩ R|, so sum r_i <= k-t.
From (k-x)(k-y) >= k(k-x-y) for x, y >= 0, applied repeatedly, prod (k-r_i) >= k^(m-1)(k - sum r_i) >= k^(m-1) t.
(If k - sum of some r_i is negative the bound is trivial; here all sums are at most k.)

*n >= 1.* For t = 0 the bound is 0. Let t >= 1. As |R| < k = |C_1|, choose e in C_1 \ R and let R' = R ∪ {e}, |R'| = k-(t-1).

- By induction on t, at least k^(m-1) C(t-1,n+1) images of the whole family avoid R'. They avoid R and do not contain e.
- By induction on n, at least k^(m-1) C(t-1,n) images B' of (A_1,...,A_m,C_2,...,C_n) avoid R'. For each,
  B' ∪ {e} is an image of the whole family (e represents C_1), it avoids R, and it contains e. The map B' -> B' ∪ {e} is injective.

The two kinds are disjoint, and C(t-1,n+1) + C(t-1,n) = C(t,n+1). QED

With R empty there are at least k^(m-1) C(k,n+1) images. This is sharp for k >= n+1: take every C_j = A_1.

## 2. The threshold

Let G = K_p v K_{s+2,b}, W the clique K_p, X and Y the sides of sizes s+2 and b, and k = p+s+2.
Put T(p) = C(p+s+2,p+1)(p+s+2)^(s+1).

**Proposition 2.** G is k-choosable iff b < T(p).

*Proof of "if".* Let L be a k-assignment and b < T(p).

*Case 1: the lists of X are pairwise disjoint.* Apply Lemma 1 with m = s+2, n = p, the lists of X as the A_i, the lists
of W as the C_j, and R empty. There are at least T(p) > b images, each of size exactly k. Hence some image B differs
from L(y) for every y in Y. Colour W ∪ X by the corresponding system of distinct representatives. Since |L(y)| = k = |B| and
L(y) != B, there is a colour in L(y) \ B for y. As Y is independent, this completes a proper L-colouring.

*Case 2: two vertices of X have a common colour c.* Colour them both with c and the rest of X arbitrarily from their lists:
at most s+1 colours are used on X. Colour W greedily with new distinct colours; at each step at most s+1+(p-1) < k colours are
forbidden. At most s+1+p = k-1 colours are used on W ∪ X, so each y in Y has a free colour.

*Proof of "only if" (the construction of Theorem 6).* Let b >= T(p). Give all of W and one vertex of X the same k-set A, and
the other s+1 vertices of X disjoint k-sets A_1,...,A_{s+1} disjoint from A. Let the lists of Y include every set I ∪ {a_1,...,a_{s+1}} with I a
(p+1)-subset of A and a_i in A_i. There are T(p) of these, each of size k. In any proper colouring W and the first vertex of X
form a clique and use a (p+1)-subset of A, so W ∪ X uses exactly the list of some y in Y, and y cannot be coloured. QED

## 3. Conclusion

chi(G) = p+2, and m-choosable implies (m+1)-choosable. So chi_l(G) - chi(G) <= s iff G is (p+s+2)-choosable iff b < T(p).
T is nondecreasing in p, so for l >= 1

    tau_s(s+2,b) = l  iff  T(l-1) <= b < T(l),

which is the conjecture, as T(l-1) = C(l+s+1,l)(l+s+1)^(s+1). QED

**Consequences.** By the paper's own remark after Question 14, that question has answer yes for a = s+2:
tau_s(s+2,b) = Theta(b^(1/(2s+2))). In the language of Gravier, Maffray and Mohar (f(H) is the least r such that
H v (edgeless graph on r vertices) is not |V(H)|-choosable), Section 2 says f(K_p v I_{s+2}) = C(k,p+1) k^(s+1). This is their value
w(H), so their conjecture f = w, false in general by arXiv:2611.07924, holds for these graphs.

## 4. Numerical check

`check.py` tests Lemma 1 (R empty) on 3745 random families with 11 parameter triples (m,n,k), and exhaustively for
m = n = 2, k = 4 with C_1, C_2 inside A_1 ∪ A_2. There was no violation, and equality holds when all C_j = A_1.

## 5. Prior art and what was not checked

No earlier proof was found with the project's lookup or web searches. The closest work is Jun Yue, *Clique partitions and
distinct color sets in list colorings*, arXiv:2611.07924 (November 2026). It proves the triangle-free case of the related conjecture and
disproves the general one. K_p v I_{s+2} contains triangles for p >= 2, and in the parts of that paper I read (introduction, preliminaries) this case
is not treated. It cites from arXiv:2403.06291 only the product bound (Lemma 20). The original papers of Gravier-Maffray-Mohar (2003) and
Wu-Zhang (2006) were not read, only their results as quoted by Yue. Zenodo, the Palomar registry and Semantic Scholar could
not be reached, and some GitHub queries hit a rate limit.

## References

- arXiv:2403.06291v3, as above.
- J. Yue, arXiv:2611.07924v1.
- S. Gravier, F. Maffray, B. Mohar, On a list-coloring problem, Discrete Math. 268 (2003) (as cited by Yue).
- B. Wu, L. Zhang, Extension of a list coloring problem, Appl. Math. Lett. 19 (2006) (as cited by Yue).
