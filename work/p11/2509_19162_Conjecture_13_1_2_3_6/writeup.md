# Conjecture 13 of "CayleyPy Growth": reversals and transposons on binary words

**Source.** *CayleyPy Growth: Efficient growth computations and hundreds of new conjectures on Cayley graphs (Brief version)*, arXiv:2509.19162v2, Section 5.2, Conjecture 13, p. 37.

**Verdict.** Parts (1), (2), (3), (6) are true; full proof below, also checked in Lean (`solution.lean`). Parts (4), (5), (7), (8), (9) follow from the formula in (3) by the short argument in the last section, which uses two classical theorems and is *not* formalized.

**Credit.** The proof is elementary. Part (2) should be regarded as at least partly known: Radcliffe, Scott and Wilmer (as quoted in a search extract) credit Christie and Irving (2001) with the theorem that the maximum reversal distance, and the maximum transposition distance, between two compatible binary strings of length n is floor(n/2). Christie and Irving also treat sorting of binary strings in polynomial time. We could not open either paper, so the key fact below (distance = number of factors `10`) may be there too. We found no source stating the growth formula or the antipodes.

## Statement

Let n >= 2, m = floor(n/2), q = n - m. Vertices: binary words of length n with m zeros and q ones. Start: the sorted word 0^m 1^q. Moves:

- reversal: x u y -> x u^R y, with |u| >= 2;
- transposon: x u v y -> x v u y, with u, v nonempty.

Both sets of moves are closed under inverses. Let a(n,k) be the number of words at distance k from the sorted word. For each of the two sets of moves:

- (1), (3): a(n,k) = C(m,k) C(q,k). So a(2m,k) = C(m,k)^2 and a(2m+1,k) = C(m,k) C(m+1,k), for 0 <= k <= m.
- (2): the largest distance is m = floor(n/2).
- (6): for n = 2m the only farthest word is (10)^m. For n = 2m+1 the farthest words are the m+1 = (n+1)/2 words (10)^i 1 (10)^(m-i), 0 <= i <= m.

Reading of (6): the paper says that for odd n "a single 1 is doubled" and counts floor(n/2)+1 such words. The case i = m, (10)^m 1, is needed for that count; there the additional 1 stands at the end instead of next to another 1.

## Proof

Let D(w) be the number of factors `10` in w.

**Step 1: a move changes D by at most 1.** Border w as 0w1. This creates no new factor `10`. The bordered word starts with 0 and ends with 1, so it has D(w) factors `10`, D(w)+1 factors `01`, and 2D(w)+1 positions where the letter changes. A reversal keeps every adjacency (up to order) except the two at the ends of u. A transposon keeps every adjacency except three. So the number of letter changes varies by at most 3. It is odd before and after, so it varies by an even number, hence by at most 2, and D varies by at most 1.

**Step 2: if D(w) > 0, one move lowers D by 1.** Take a maximal run of ones that is followed by a zero, and the maximal run of zeros after it: w = x 1^a 0^b y with a, b >= 1, x empty or ending in 0, y empty or beginning with 1. Put w' = x 0^b 1^a y. It arises from w by reversing 1^a 0^b, and also by exchanging the two blocks 1^a and 0^b. The factor `10` between the blocks disappears and none is created, so D(w') = D(w) - 1.

**Step 3: distance = D.** D(w) = 0 holds only for the sorted word. By Step 2 the distance from the sorted word is at most D(w), and by Step 1 at least D(w). This holds for both sets of moves, which gives (1).

**Step 4: counting.** A word with D(w) = k has a unique form 0^(c_0) 1^(d_1) 0^(c_1) 1^(d_2) ... 1^(d_k) 0^(c_k) 1^(d_(k+1)) with c_0, d_(k+1) >= 0 and all other exponents >= 1, where the c_i sum to m and the d_i sum to q. There are C(m,k) choices of (c_0,...,c_k) and C(q,k) choices of (d_1,...,d_(k+1)). This gives (3). (The Lean proof counts by a recursion on the first letter instead.)

**Step 5: God's number and antipodes.** Each factor `10` uses its own zero, so D(w) <= m. The number of words with D = m is C(m,m) C(q,m), which is 1 for q = m and m+1 for q = m+1. In particular it is positive, so the maximum is m. The words (10)^m, respectively (10)^i 1 (10)^(m-i) for 0 <= i <= m, have D = m, and the latter are m+1 different words (the factor `11`, or the final 1, shows i). So these are all of them. QED

## Remaining parts of the conjecture (not formalized)

By (3) and Vandermonde, the distance X of a uniformly random word has P(X=k) = C(m,k) C(q,k) / C(n,m), a hypergeometric distribution (draw m objects out of n, of which q are marked).

- **(4)** a(n,k)/a(n,k-1) = (m-k+1)(q-k+1)/k^2 >= 1 exactly when k <= (m+1)(q+1)/(n+2). For q = m the right side is (m+1)/2, for q = m+1 it is (m+1)/2 + (m+1)/(2(2m+3)), which is less than (m+1)/2 + 1/4. So floor((m+1)/2) is a mode. This equals floor((n+1)/4) except when n = 2m with m odd; then the ratio is exactly 1 at k = (m+1)/2 and there are two modes, (m-1)/2 = floor((n+1)/4) and (m+1)/2. So floor((n+1)/4) is always a mode, and it is the only one unless n = 2 mod 4.
- **(5)** The mean is mq/n: n/4 for even n and (n^2-1)/(4n) for odd n. The variance is V = m^2 q^2 / (n^2 (n-1)), about n/16.
- **(7)** For even n, a(n,k) = a(n,m-k), so the skewness is 0. For odd n it tends to 0 by the next point.
- **(7), (8), (9)** The polynomial sum_k C(m,k) C(q,k) x^k has only real roots, by Malo's theorem applied to (1+x)^m and (1+x)^q; its coefficients are positive, so the roots are negative. Hence X is distributed as a sum of independent Bernoulli variables with some parameters p_i, and V = sum p_i(1-p_i). The third and fourth cumulants are sum p_i(1-p_i)(1-2p_i) and sum p_i(1-p_i)(1-6p_i(1-p_i)), both at most V in absolute value. So |skewness| <= V^(-1/2) and |excess kurtosis| <= 1/V, and both tend to 0. ("Kurtosis" in (8) must mean excess kurtosis.) As V tends to infinity, the central limit theorem for bounded independent summands gives the Gaussian limit.

## Checks

- `verify.py`: breadth-first search for both sets of moves, 2 <= n <= 16. It confirms distance = D, the growth formula, the list of antipodes and the mode.
- `moments.py`: exact arithmetic for 2 <= n <= 400. It confirms the mode, mean, variance, the vanishing third central moment for even n, and the kurtosis bound (and a closed form for the skewness for odd n, in floating point).
- `solution.lean`: accepted by the project's checker, id `own_arXiv_2509_19162_Conjecture_13_1_2_ee0cc0f4`; axioms used: propext, Classical.choice, Quot.sound. The formal statement also includes that the graphs are connected, because Mathlib's `dist` is 0 for unreachable vertices.

## What remains uncertain

Only novelty. Not opened: Christie-Irving 2001 and Radcliffe-Scott-Wilmer 2005 (seen only through search extracts and through the introduction of arXiv:math/0602456), Zenodo, the Palomar registry, Semantic Scholar. The GitHub search by content returned nothing, but the search for issues naming the arXiv number was rate limited and must be repeated.

## References

- arXiv:2509.19162v2, Conjecture 13.
- D. A. Christie, R. W. Irving, Sorting strings by reversals and by transpositions, SIAM J. Discrete Math. 14 (2001), 193-206.
- A. J. Radcliffe, A. D. Scott, E. L. Wilmer, Reversals and transpositions over finite alphabets, SIAM J. Discrete Math. 19 (2005), 224-244.
- C. Hurkens et al., Prefix reversals on binary and ternary strings, arXiv:math/0602456 (introduction read, for the context of the two papers above).
