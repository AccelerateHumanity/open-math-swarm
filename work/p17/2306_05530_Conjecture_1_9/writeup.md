# Conjecture 1.9 of Can and Sakran, "On Generalized Wilf Conjectures"

Source: M. B. Can, N. Sakran, arXiv:2306.05530v1; Port. Math. 81 (2024), 21-55. Read in the arXiv version, page 6.

**Verdict: true. Elementary proof below; formalized in `solution.lean`.**

## Statement

Let M = P(n,N) be the monoid of n x n matrices (n >= 2) with natural entries, first row (1, a_1, ..., a_{n-1}) and
other rows those of the identity. Let S be a submonoid of M with M \ S finite, and T = phi(S) in N^d, d = n-1, its set of
first rows (a_1, ..., a_d). Then

    c_M(S) / c(T)  <=  n_M(S) / n(T).                                  (4)

Here r = r_M(S) is the least positive integer k with U(n,N)_k ∩ M contained in S, where U(n,N)_k is the set of matrices of U(n,N)
with largest entry >= k, together with 1_n; c_M(S) = r^d; n_M(S) = |{1_n} ∪ S \ U(n,N)_r|. With H = N^d \ T and
D = {a in N^d : a <= b for some b in H} (componentwise order), c(T) = |D| and n(T) = |D ∩ T|.

For S = M the set D is empty and (4) reads 1/0 <= 1/0, so (4) is a statement about S != M. (In Lean x/0 = 0, so
that degenerate case holds as 0 <= 0; the file also proves that both denominators are positive when S != M.)

## Proof

Let S != M, B = {a in N^d : a_i < r for all i} and g = |H|. Then 0 < g < infinity.

1. H is contained in B: if some a_i >= r, the matrix of a lies in U(n,N)_r ∩ M, hence in S, so a is in T.
2. phi maps {1_n} ∪ S \ U(n,N)_r bijectively onto B ∩ T. If r = 1, both are the one-element sets given by the
   identity (U(n,N)_1 is everything, and B = {0}). If r >= 2, the diagonal ones do not affect whether the maximum is
   >= r, and the identity corresponds to 0, which is in B ∩ T.
   Hence n_M(S) = |B| - g = r^d - g, while c_M(S) = |B| = r^d.
3. H is contained in D, so n(T) = c(T) - g. B is closed downwards and contains H, so D is contained in B and
   c(T) <= c_M(S).
4. 0 is in T and lies below any hole, so n(T) >= 1 and c(T) >= 1.
5. Finally
   n_M(S) c(T) - c_M(S) n(T) = (c_M - g) c - c_M (c - g) = g (c_M(S) - c(T)) >= 0,
   and dividing by c(T) n(T) > 0 gives (4). QED

**Equality.** As g > 0, equality holds in (4) exactly when c(T) = r^d, that is D = B, that is when (r-1, ..., r-1) is not in
T. This is the case of equality (3) in the paper.

**Consequence.** By (4), c_M/n_M <= c/n, and e(S) = e(T). So for S != M the Generalized Wilf Conjecture 1.8 for T,
d c(T) <= e(T) n(T), implies Conjecture 1.7 for S, d c_M(S) <= e(S) n_M(S). (For S = M, 1.7 is the equality d = d.)
Neither conjecture is settled by this.

## Checks

`check.py` enumerates all monoids T in N^d by genus and tests the inequality from the definitions: d = 1 up to genus 12 (1412
monoids), d = 2 up to genus 7 (2845), d = 3 up to genus 5 (1592), d = 4 up to genus 4 (987). There is no violation.
The paper's Example 6.12 prints (c_M, c, n_M, n) = (36, 34, 12, 8). Steps 2 and 3 force c_M - n_M = c - n = g, but
these differences are 24 and 26. Counting in Figure 4 gives 24 holes, n_M = 12, c = 32 and n = 8, so the printed 34 should be 32; (4) holds
with either value.

## Prior art and uncertainty

The argument is very short and may have been noticed elsewhere. No published proof was found by web search (extracts only), GitHub search
(partly rate limited) or the local trackers. The follow-up paper arXiv:2407.06319 was searched by keyword and only cites
the source. The journal version, Zenodo, the Palomar registry and citation lists could not be opened.
