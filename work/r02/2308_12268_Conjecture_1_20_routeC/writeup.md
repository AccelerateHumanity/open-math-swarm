# P-cliques in ordered r-graphs: exact extremal numbers for many patterns

**Source.** M. Anastos, Z. Jin, M. Kwan, B. Sudakov, *Extremal, enumerative and probabilistic results on ordered hypergraph matchings*, arXiv:2308.12268 (Forum Math. Sigma 2025), Conjecture 1.20.

**Conjecture 1.20.** For r, n, m >= 1 and every r-partite r-pattern P,
ex_<(n, P^(m)) = C(n,r) - C((n - r(m-1))^+, r).

**Verdict: partial.** The conjecture is proved here for a large family of patterns and all n, m (Theorem 1). It is contained in a stronger theorem of route B, see below. For r = 3 this leaves only the pattern |AB|AB|AB|. For all patterns the upper bound is improved from O(r^2 (m-1) C(n,r-1)) for large n to 2r(m-1) C(n-1,r-1) for all n (Theorem 3), which is asymptotically twice the conjectured value for fixed r and m = o(n). The full conjecture remains open.

**Relation to route B of this project** (`../2308_12268_Conjecture_1_20_routeB/writeup.md`, found independently at the same time). Its Theorem 1 gives the exact value whenever eps has no three consecutive equal signs. That contains Theorem 1 below, and strictly more (for example ++-++). The proof here is different and shorter: it uses only the Capoyleas-Pach theorem instead of RSK. Theorems 2 and 3, for all patterns, are not in route B.

## 0. Conventions and what was known

Write k = m-1. Encode P by signs eps in {+,-}^r: block i is + if it is AB and - if it is BA; eps and -eps give the same pattern. An r-set is written e = (e_1 < ... < e_r). Then P^(m) is a set of m edges that can be numbered e^1,...,e^m so that for every i the sequence e^1_i,...,e^m_i is strictly increasing if eps_i = + and strictly decreasing if eps_i = - (**monotone**), and max_t e^t_i < min_t e^t_{i+1} for every i < r (**separated**).

Call i in {1,...,r-1} an *equal pair* if eps_i = eps_{i+1}, and give it the sign eps_i. Let E be the set of equal pairs, q = |E|.

**Fact 0.** If edges e^1,...,e^m are monotone, then separation at i is automatic when i is not an equal pair. Indeed for (+,-) max e_i = e^m_i < e^m_{i+1} = min e_{i+1}; for (-,+) use e^1. At an equal pair of sign + separation means e^m_i < e^1_{i+1}; at one of sign - it means e^1_i < e^m_{i+1}.

Known: the lower bound for all P; equality for m <= 2, for r = 2, and for all m when E is empty (the alternating pattern) (Theorems 1.17, 1.18, 9.5 of the source). The case r = 2 crossing is due to Capoyleas and Pach (J. Combin. Theory Ser. B, 1992):

(CP) a graph on N ordered vertices without m edges x^1<...<x^m<y^1<...<y^m, (x^t,y^t) being the edges, has at most C(N,2) - C((N-2k)^+,2) edges.

It is used below as a black box, as quoted in the source.

## 1. Results

**Theorem 1.** Suppose the signs of the equal pairs, read from left to right, alternate (this includes q <= 1). Then ex_<(n, P^(m)) = C(n,r) - C((n-r(m-1))^+, r) for all n, m >= 1.

For r = 3 the theorem covers ++- and +--; with the known alternating case +-+ only +++ remains. For r = 4 it covers ++-+, +-++, +--+, ++--; what remains is ++++, +++-, +---.

**Theorem 2.** Let E be nonempty and split into p nonempty subsets J_1,...,J_p, in each of which the signs alternate from left to right. Then for all n, m
ex_<(n, P^(m)) <= sum_{a=1}^p [ C(n,r) - C((n - (r-q+|J_a|)(m-1))^+, r) ].

Theorem 1 is the case p = 1, J_1 = E (for q = 0 it is Theorem 1.18(3) of the source).

**Theorem 3.** For every r-partite r-pattern P and all n, m >= 1, ex_<(n, P^(m)) <= 2r(m-1) C(n-1, r-1).

For the pattern |AB|...|AB| Theorem 2 with p = r-1 singletons gives (r-1)[C(n,r)-C((n-2(m-1))^+,r)], essentially the bound 2(r-1)(m-1)C(n,r-1) of Furedi, Jiang, Kostochka, Mubayi and Verstraete quoted in the source as (1.2).

## 2. Crossings in a truncated triangle

**Lemma 1.** Let X = [l1,l2], Y = [r1,r2] be integer intervals, R = {(x,y) : x in X, y in Y, x < y}, and let H be a subset of R without an *m-crossing*, that is, cells (x^t,y^t) with x^1<...<x^m<y^1<...<y^m. Then |R \ H| >= |U|, where U = {(x,y) in R : x+k in X, y+k in Y, y-x > k}.

*Proof.* If U is empty there is nothing to prove; so l1+k <= l2, r1+k <= r2 and l1 < r2. Put a = l1, b = r2, p = l2, q' = r1.

*Case p < q'-1.* Then x < y throughout X x Y. Split R into diagonals y-x = const. A diagonal meets R in a run of s consecutive cells; any m cells of it form an m-crossing, as all x <= p < q' <= all y. So H misses at least (s-k)^+ cells of it, and U has exactly (s-k)^+ cells on it (for x <= p-k, y >= q' the condition y-x > k is automatic).

*Case p >= q'-1.* Let D = {(x,y) : a <= x < y <= b}, N = b-a+1 (a negative N does not occur). D \ R is the union of A = {y < q'} and B = {x > p} (inside D); they are disjoint, since a common cell would have y < q' <= p+1 <= x. Call a cell long if y-x > k and short otherwise. A short cell is in no m-crossing: there y^t - x^t >= m = k+1. So H together with all short cells of D \ R is without m-crossing, and by (CP)
|R \ H| + |long A| + |long B| >= C((N-2k)^+,2) = |T|, where T = {(x,y) in D : y <= b-k, y-x > k}.
It remains to show |T| >= |U| + |long A| + |long B|. 
- U is contained in T, and its cells have y >= q', x <= p-k. 
- long A is contained in T, because y <= q'-1 = r1-1 <= b-k-1; its cells have y < q'. 
- (x,y) -> (x-k,y-k) maps long B injectively into T: x-k > p-k >= a and y-k <= b-k. The image has x > p-k. 

U is disjoint from the other two sets. A cell in long A and in the image of long B would have y <= q'-1 <= p and x >= p-k+1, so y-x <= k-1, contradicting y-x > k. QED

(|T| = C((N-2k)^+,2): replace (x,y) by (x,y-k) and count pairs in N-2k consecutive integers.)

## 3. Classes

Let J be a nonempty set of equal pairs whose signs alternate. Define tau : {1,...,r} -> {x,y}, constant except that it changes between i and i+1 exactly for i in J, namely from x to y if i has sign + and from y to x if i has sign -. Because the signs alternate along J this is consistent.

For integers x, y let e + (x,y) be the vector with coordinates e_j + eps_j tau(j) (tau(j) read as the number x or y). Two r-sets are in the same *J-class* if one is of this form for the other. Fix a class and a member as origin, so that members correspond to certain pairs (x,y). A pair (x,y) gives an r-subset of [n] iff

1. all coordinates lie in [1,n]: conditions on x alone or on y alone;
2. gap_i := e_{i+1}-e_i >= 1 for i not in J: as tau(i) = tau(i+1), these again involve x alone or y alone;
3. gap_i >= 1 for i in J: here gap_i = (y-x) + const_i for both signs. (For sign +: e_i carries +x and e_{i+1} carries +y. For sign -: e_i carries -y and e_{i+1} carries -x.)

All conditions are linear, so 1 and 2 say that x and y lie in integer intervals, and after translating x by a constant, 3 says x < y, with

(*) y - x = min_{i in J} gap_i.

So a class is a region R as in Lemma 1. Since J is nonempty, both variables occur, and distinct pairs give distinct r-sets.

**The number of forced misses.** For a class let U be as in Lemma 1. By the above, an r-set e is in the U of its class iff e + k eps (coordinates e_j + k eps_j) is again an r-subset of [n] and gap_i > k for all i in J. This means: e_1 > k if eps_1 = -; e_r <= n-k if eps_r = +; gap_i > 2k for each pair (+,-); gap_i > k for i in J; and only gap_i >= 1 for pairs (-,+) and for equal pairs outside J. The number of such e is C((n - Dk)^+, r) with D = [eps_1=-] + [eps_r=+] + 2 #(+,-) + |J|. The slot between i and i+1 satisfies [eps_i=+] + [eps_{i+1}=-] = 2, 0, 1 for (+,-), (-,+), equal pairs; summing over all slots including the two ends gives [eps_1=-] + [eps_r=+] + 2 #(+,-) + q = r. Hence D = r - q + |J| and

(**) the sum of |U| over all J-classes is C((n - (r-q+|J|)k)^+, r).

## 4. Proof of Theorem 2, hence of Theorem 1

Let G be P^(m)-free. Choose for each e in G an equal pair i(e) in E at which gap_i is smallest among all equal pairs, and let G_a be the set of e with i(e) in J_a. Fix a, put J = J_a, and take a J-class.

*Claim. G_a restricted to the class has no m-crossing in the coordinates (x,y).* Suppose x^1<...<x^m<y^1<...<y^m is one, with edges e^1,...,e^m. Coordinate j moves with x or y in direction eps_j, so the edges are monotone. We check separation; by Fact 0 only at equal pairs i.
- i in J, sign +: e_{i+1}-e_i = y-x+c with c >= 0 by (*), and e^1_{i+1} - e^m_i = y^1 - x^m + c > 0. 
- i in J, sign -: e_i carries -y and e_{i+1} carries -x, so e^m_{i+1} - e^1_i = y^1 - x^m + c > 0. 
- i in E \ J: both coordinates move with the same variable, so gap_i is a constant g on the class. By the choice of i(e) and (*), g >= y^t - x^t for every t. If the variable is x, the displacement of e_i between e^1 and e^m is x^m - x^1 < y^1 - x^1 <= g. If it is y, it is y^m - y^1 < y^m - x^m <= g. So the larger value of the i-th coordinate is less than its smaller value plus g, which is the smaller value of the (i+1)-st coordinate. 

Thus e^1,...,e^m form P^(m), a contradiction. This proves the claim.

By Lemma 1, |G_a| restricted to a class is at most |R|-|U|. Summing over the classes with (**) gives |G_a| <= C(n,r) - C((n-(r-q+|J_a|)k)^+, r), and summing over a gives Theorem 2. If p = 1 then |J_1| = q and the bound is C(n,r) - C((n-rk)^+, r). The matching lower bound is Theorem 1.18(1) of the source. QED

## 5. Proof of Theorem 3

Let G be P^(m)-free. For e in G consider the numbers: gap_i for equal pairs i; gap_i / 2 for the other i in {1,...,r-1}; e_1; and n+1-e_r. Assign e to one of these r+1 *types* at which the minimum is attained, and call the minimum mu(e).

**Type i, not an equal pair.** Let delta = eps or -eps be such that moving along delta makes gap_i smaller (by 2 per step). Split the r-sets into lines {e + l delta}. Suppose a line contains m edges of this type; number them along delta. They are monotone. The displacement between first and last is less than gap_i(e^1)/2 = mu(e^1), which is at most every gap at an equal pair, and these gaps are constant on the line. So the edges are separated and form P^(m), a contradiction. Hence at most k edges of this type lie on each line. If e is of this type, let l be the largest integer with 2l < gap_i(e). Then e + l delta is an r-subset of [n]: l < mu(e), so gaps at equal pairs do not change, other gaps are at least 2 mu(e) - 2l > 0, e_1 - l > 0 and e_r + l < n+1. Its i-th gap is 1 or 2. A line contains exactly one point at which the i-th gap is 1 or 2, so the number of lines used is at most the number of r-sets with gap_i in {1,2}, i.e. C(n-1,r-1) + C(n-2,r-1). This type has at most 2k C(n-1,r-1) edges.

**The two end types.** For the type n+1-e_r let delta = eps or -eps with delta_r = +. In the same way a line has at most k edges of this type (the displacement is less than n+1-e_r(e^1) = mu(e^1)), and with l = n-e_r = mu(e)-1 the set e + l delta is an r-subset of [n] containing n. So there are at most C(n-1,r-1) lines and k C(n-1,r-1) edges. The type e_1 is symmetric. Both together: 2k C(n-1,r-1).

**Type i, an equal pair.** Replacing eps by -eps, let its sign be +. Use the {i}-classes: coordinates j <= i move with x and coordinates j > i with y, and normalise so that y - x = gap_i. As in Section 4 the edges of this type in a class have no m-crossing: gaps at other equal pairs are constant and at least mu(e^t) = y^t - x^t. For an integer z call z a *position* of the class if the pair (z,z+1) is a member (then its gap_i is 1). The positions form an interval of integers; let L be its length. If (x,y) is an edge of this type, then x is a position, and y-1 is a position: to reach (x,x+1) or (y-1,y) one part of the edge moves by y-x-1 = mu(e)-1 steps, which keeps the r-set valid as before (gaps other than gap_i at equal pairs are constant, other gaps change by at most 2(mu(e)-1), and the ends have room mu(e)-1). So all x and y used lie in an interval of L+1 integers, and L >= 1 if the class has an edge of this type. By (CP) with N = L+1 the class has at most C(N,2) - C((N-2k)^+,2) edges of this type. This is at most 2k(N-1) = 2kL: for N >= 2k it equals 2kN - k(2k+1) <= 2kN - 2k if k >= 1 (and is 0 if k = 0), and for N < 2k it is N(N-1)/2 <= 2k(N-1). The sum of L over all classes is the number of r-sets with gap_i = 1, which is C(n-1,r-1). So this type has at most 2k C(n-1,r-1) edges.

Adding up: (r-1) 2k C(n-1,r-1) + 2k C(n-1,r-1) = 2rk C(n-1,r-1). QED

**Remark (combination with route B; conditional on its lemma on stack regions, which was read but not checked line by line here).** Let l >= 2 be the length of the longest run of equal signs in eps. Split E into J_1,...,J_{l-1}, each with at most one equal pair from every run. Between two consecutive members of J_a of the same sign there is then a pair (+,-), at which tau may also change; the classes become stack regions. A good chain in route B's sense spans a box inside the region, so its displacement in either variable is less than the smallest J_a-gap of one of its end edges, and the argument of Section 4 goes through. This gives the bound of Theorem 2 with p = l-1.

## 6. An observation on the general case (computational evidence only)

Let U be a subspace of K^n of codimension r(m-1). If no nonzero element of the exterior power Lambda^r U is supported (in the standard basis) on G, then |G| <= C(n,r) - dim Lambda^r U = C(n,r) - C(n-r(m-1),r). So the conjecture would follow from:

(E) for suitable (e.g. generic) U, every nonzero element of Lambda^r U has a P^(m) in its support.

`ext_test.cpp` tests this for one random U over a prime field, and for one U coming from a moment curve, on randomly generated maximal P^(m)-free families. No failure was found for r = 2, m = 3, n = 9 (300 families per pattern, random U only), r = 3, m = 2, n = 7, 9 (300 families) and r = 3, m = 3, n = 11 (100 families), for all sign patterns including +++. (E) is not proved here, and these are samples, not exhaustive checks.

## 7. Verification

`verify.py` (output in `verify_out.txt`) checks: Lemma 1 with equality on 252 random regions with N <= 8, m <= 3, by an exact solver; that classes are regions as in Section 3; the count (**); the per-class bound of Section 4, the per-type bounds of Section 5 and the final bounds, on random maximal P^(m)-free families for all patterns with (r,n,m) = (3,7,2), (3,9,2), (3,10,3), (3,11,3), (4,9,2), (4,10,2), (5,11,2), and for ++-- with (4,13,3). These are sanity checks; the proofs do not depend on them. There is no Lean formalisation.

## 8. What remains open

Together with route B: all patterns with three consecutive equal signs, for m >= 3, first of all |AB|AB|AB| with m = 3. There the class argument loses a factor.

**Literature check.** The project's tracker/GitHub lookup and three web searches found no settlement and no statement of Theorems 1-3. Zenodo, the Palomar registry and Semantic Scholar's citation list could not be opened. Capoyleas-Pach and Furedi et al. were used as quoted in the source, not read.

## References

1. M. Anastos, Z. Jin, M. Kwan, B. Sudakov, arXiv:2308.12268.
2. V. Capoyleas, J. Pach, A Turan-type theorem on chords of a convex polygon, J. Combin. Theory Ser. B 56 (1992).
3. Z. Furedi, T. Jiang, A. Kostochka, D. Mubayi, J. Verstraete, results on convex geometric and ordered hypergraphs, as cited in [1] as [30].
