# Question 4.2 of "Matchings avoiding ordered patterns" (arXiv:2512.15461): the answer is no

**Source.** Question 4.2 (Section 4.1) of arXiv:2512.15461v2.

**Statement.** An ordered graph has vertex set [n] = {1,...,n}. For disjoint edges xy, uv (x<y, u<v): *separated* if [x,y] and [u,v] are disjoint, *nested* if one interval contains the other, *crossing* otherwise. Nest-M_k, Cross-M_k, Sep-M_k are the k-edge matchings all of whose pairs are nested, crossing, separated. Write ex(n,k) = ex_<(n,{Nest-M_k, Cross-M_k, Sep-M_k}). For n >= 2k and k >= 3 the paper proves (k-1)n <= ex(n,k) <= (k-1)n + O(k^3) and asks whether ex(n,k) = (k-1)n for k >= 3.

**Verdict.** No, and not only for small n: equality fails for *every* k >= 3 and *every* n >= 2k. Moreover ex(n,k) is determined exactly for odd k, and up to an additive 2k-2 for even k.

Notation: C(m) = m(m-1)/2, and

    f(n,k) = C(n-k+1) - C(n-2k+2) + sum_{l=1}^{k-1} min( n-l , (k-1)(l+1) ).

## Theorem

Let k >= 3, n >= 2k.

1. ex(n,k) > (k-1)n.
2. If k is odd, ex(n,k) = f(n,k).
3. If k is even, f(n,k) - min(n-2k+1, 2k-2) <= ex(n,k) <= f(n,k); for n >= k^2-1 the lower bound improves to f(n,k) - (2k-4).
4. For n >= k^2-1, f(n,k) = (k-1)n + k(k-1)(k-2)/2. So the excess over (k-1)n is k^3/2 + O(k^2) for such n, and the paper's O(k^3) has the right order.
5. ex_<(n,{Cross-M_k, Sep-M_k}) = f(n,k) for all n >= 2k. (The paper's Theorem 2.9 gives this for n >= 2k^2; for n < k^2-1 its upper bound is not attained.)

For example ex(n,3) = 13, 16 for n = 6, 7 and ex(n,3) = 2n+3 for n >= 8.

Part 1 is proved in Lean (`solution.lean`, theorem `always_larger`). Parts 2-5 are proved below; they use a published theorem for the upper bound and are not formalized.

## Smallest counterexample

n=6, k=3: K_6 minus {2,5},{3,4} has 13 > 12 edges. The only nested, crossing and separated 3-matchings on 6 vertices are {16,25,34}, {14,25,36}, {12,34,56}; each uses a deleted edge.

## Upper bound: ex(n,k) <= ex_<(n,{Cross-M_k,Sep-M_k}) <= f(n,k)

The length of xy is y-x. Call an edge long if its length is >= k, short otherwise.

*Long edges.* By Corollary 2.7 of the paper (which follows from its Theorem 1.6, ex_<(n,Cross-M_k) = 2(k-1)n - C(2k-1)), a graph without Cross-M_k has at most (k-1)n - C(2k-1) + C(k) = C(n-k+1) - C(n-2k+2) long edges.

*Short edges.* Fix l with 1 <= l <= k-1. Split the n-l pairs {x,x+l} into l+1 classes according to x mod l+1. Two pairs of one class are separated, so a graph without Sep-M_k has at most k-1 edges in each class. The class sizes are the floor and ceiling of (n-l)/(l+1), so either all are >= k-1 or all are <= k-1. Hence at most min(n-l,(k-1)(l+1)) edges have length l. Summing over l gives f(n,k).

(The paper uses (k-1)(l+1) for every l; the minimum is what makes the bound sharp for small n.)

## Construction

Put a = floor(k/2), b = k-1-a. The *hubs* are the a first and the b last vertices, k-1 in total. Choose *piercing points* v_1 < ... < v_{k-1}:

* if n <= k^2-1: v_j = floor(j(n+1)/k);
* if n > k^2-1: v_j = jk for j <= k-2, and v_{k-1} = n+1-k.

G consists of all pairs u<w such that the interval [u,w] contains some v_j, and which are short or have a hub as an endpoint (more precisely, u <= a or w > n-b). If k is even, delete also the pairs {c,c+1} with k <= c <= n-k.

**No separated k-matching.** Its k intervals would be disjoint, and each contains one of k-1 piercing points.

**No crossing k-matching.** If k edges pairwise cross, each of the other k-1 edges has exactly one endpoint strictly inside a given edge xy, and these are distinct, so y-x >= k. So all k edges are long, and each uses a hub. They are disjoint and there are only k-1 hubs.

**No nested k-matching.** Suppose there is one.

*Long edges in it: at most max(a,b) = floor(k/2).* Suppose some long edge xy has x > a. Then y > n-b. Let x'y' be another long edge. If it contains xy then y' > y > n-b. If it lies inside xy then x' > x > a, so y' > n-b as it is long. So either all long edges have their left endpoint among the a left hubs, or all have their right endpoint among the b right hubs.

*Short edges in it: at most floor((k-1)/2).* Let there be s >= 1 of them. The outermost one spans at most k vertices and contains all 2s endpoints, so 2s <= k. For odd k this is the claim. Let k be even, and let {c,c'} be the innermost short edge. If c' = c+1, this edge contains no other edge, so the other k-1 edges all contain it, which gives k-1 <= c-1 and k-1 <= n-c-1, i.e. k <= c <= n-k; but such edges were deleted. So c' > c+1, the vertex c+1 is not an endpoint of a short edge of the matching, and 2s+1 <= k.

The total is at most floor(k/2) + floor((k-1)/2) = k-1 < k, a contradiction.

## Counting

*Every long pair with a hub is in G.* If n <= k^2-1, the blocks of consecutive vertices between piercing points (and at the two ends) have at most k-1 vertices, so an interval of length >= k contains a piercing point. If n > k^2-1, a long pair with u <= a contains v_1 = k, because u <= k <= u+k <= w; symmetrically a long pair with w > n-b contains v_{k-1} = n+1-k.

The long pairs avoiding the hubs are the pairs of length >= k among n-k+1 consecutive vertices, C(n-2k+2) of them, out of C(n-k+1) long pairs. So G has C(n-k+1) - C(n-2k+2) long edges.

*Short pairs containing a piercing point.* Fix l <= k-1. The piercing points leave k blocks, of sizes g_0,...,g_{k-1} with sum n-k+1, and the number of unpierced pairs of length l is sum_i max(0,g_i-l). In the first case the g_i differ by at most 1, so all are >= l or all are <= l. In the second case all are >= k-1 >= l. In both cases the sum is max(0, n-k+1-kl), and

    (n-l) - max(0, n-k+1-kl) = min( n-l , (k-1)(l+1) ).

So before the deletion G has exactly f(n,k) edges. This proves part 2.

*Deletion, k even.* There are n-2k+1 pairs {c,c+1} with k <= c <= n-k, and at most 2(k-1) pairs {c,c+1} contain a piercing point. This proves part 3. If n >= k^2-1 then v_1 = k and v_{k-1} = n+1-k, and the pierced pairs {k-1,k} and {n+1-k,n+2-k} lie outside the deleted range, so 2k-4 edges are lost.

*Part 4.* If n >= k^2-1 then every minimum equals (k-1)(l+1), and
f(n,k) = (k-1)n - C(2k-1) + C(k) + (k-1)(C(k+1)-1) = (k-1)n + k(k-1)(k-2)/2.

*Part 5.* Take all k-1 hubs on the left (a = k-1, b = 0) and delete nothing. The arguments for separated and crossing matchings do not change. The counting also holds: a long pair with u <= k-1 contains v_1 = k when n > k^2-1. So f(n,k) is attained.

*Part 1.* We have C(n-k+1) - C(n-2k+2) = (k-1)n - (k-1)(3k-2)/2. Let D be the number of deleted edges (D = 0 for odd k). It is enough that

    sum_{l=1}^{k-1} min(n-l,(k-1)(l+1)) - D > (k-1)(3k-2)/2.

The terms are at least 2k-2 for l=1 and at least 2k-l for l >= 2, with sum 3k(k-1)/2 - 1 = (k-1)(3k-2)/2 + (k-2). This settles odd k. For even k (so k >= 4), D <= 1+t with t = min(n-2k, 2k-3), and the term l=3 is at least 2k-3+t, because n-3 >= 2k-3+t and 4(k-1) >= 2k-3+t. So the left side exceeds the right by at least (k-2) + t - (1+t) = k-3 > 0. QED

## Verification

* `solution.lean`: accepted by the checker (id own_arXiv_2512_15461_Question_4_2_44098704; axioms propext, Classical.choice, Quot.sound). `Statement` is the equality for all k >= 3, n >= 2k. `solution` is its negation. `always_larger` is part 1 for every k >= 3 and n >= 2k. For a uniform treatment the Lean construction deletes the pairs {c,c+1} for all k >= 4, not only for even k.
* `verify.py`: for 3 <= k <= 8 and 2k <= n <= k^2+5, builds G, computes the largest nested, crossing and separated matchings by dynamic programming, and compares the edge count with f(n,k) and with the bounds in part 3. For 3 <= k <= 7 it does the same for part 5.
* `sa.cpp`: independent simulated annealing (lower bounds only). It found exactly f(n,k) in every odd case tried (k=3: n=6,7,8,10,12; k=5: n=10,11,12,14,18) and never more than f(n,k).

## What remains open

The exact value for even k. The construction is not always optimal there: for k=4 and 13 <= n <= 18 the annealing found 3n+9, against 3n+8 from the construction for n >= 15 and the upper bound 3n+12.

## Prior art and sources

GitHub search and web searches found no earlier answer. arXiv:2609.14484 treats nonnested matchings; a text search found no treatment of this question. One GitHub issue (the-omega-institute/trureturing 45595) names an ordered-matching refutation of Bošković-Keszegh Problem 43; by its title this is a different problem, but its text could not be opened. Zenodo, the Palomar registry and Semantic Scholar could not be reached from the machine used.

## References

* Matchings avoiding ordered patterns, arXiv:2512.15461v2: Definition 1.3, Theorem 1.6, Corollary 2.7, Theorem 2.9, Question 4.2.
* Minimum blockers and extremal graphs for nonnested matchings, arXiv:2609.14484v2 (related, not used).
