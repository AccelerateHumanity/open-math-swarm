# Middle orders on B_n: proof of Conjecture 8.4 for W = B_n and of Conjecture 8.6

Source: L. Schwob, *Middle orders: all distributive lattices between weak and Bruhat*, arXiv:2606.12129v2, Conjectures 8.4 and 8.6.

**Verdict.** Both statements are proved: 8.4 for B_n, all n >= 3; 8.6 for B_n, all n >= 1 and all k. The proof is by hand except for three finite computations: the middle orders of S_4 (5) and B_3 (8, a group with 48 elements), enumerated completely with a SAT solver from the rhombus property, and a table look-up (Lemma 7). `verify.py` does all three. The Lean file is a statement with an unproved theorem (`draft.lean`); there is no machine-checked proof.

## 0. Statement and conventions

A *middle order* on W (or W_J, or ^JW) is a distributive lattice order L with weak <= L <= Bruhat, where weak is the right weak order (prefix order). Every w is uniquely w_J · ^Jw with w_J in W_J, ^Jw in ^JW.

**Theorem A (8.4 for B_n).** For n >= 3 every middle order on B_n is the product of a middle order on W_J and one on ^JW for some J = S \ {s_k}.

**Theorem B (8.6).** For J = S \ {s_k} in B_n the middle orders on ^JW are exactly the sorting orders of
(i) ϖ_{k,1}...ϖ_{k,k}, ϖ_{k,i} = k k+1 ... n ... i+1 i, and
(ii) ω_{k,1} ω_{k+1,2} ... ω_{n-1,n-k} ω_{n,1} ... ω_{n,k}, ω_{j,i} = j j-1 ... i.

*Model.* B_n = signed words x = x_1...x_n (|x_i| a permutation of 1..n) with values ordered as integers and **identity = (-n, ..., -2, -1)**. Right multiplication by s_i (i<n) swaps positions i, i+1 and goes up iff x_i < x_{i+1}; s_n negates position n and goes up iff x_n < 0. The *full word* of x is x_1..x_n,-x_n..-x_1. (This is the usual model after renaming values; s_{n-1}s_n has order 4.) Left multiplication acts on values. Put m = n-k. For J = S\{s_k}, call a value *small* if its absolute value is <= m, *large* otherwise. W_J = A_{k-1} x B_m permutes the negative large values among themselves and the small values among themselves.

In x = x_J · ^Jx, the window of x_J is: the k negative large values in the order in which they are read in the full word of x, followed by the small letters of x in order. ^Jx is recorded by the *type word* of x: replace each negative large letter by N, small by 0, positive large by P; in ^Jx itself the letters N, then the letters 0, then the letters P each increase from left to right, N's using -n,-n+1,..., P's using m+1, m+2, ....

*Gradedness.* Let L be a middle order. A maximal weak chain from id to w_0 has l(w_0)+1 elements and no Bruhat chain is longer, so it is a maximal chain of L; a distributive lattice is graded, so L is graded with rank function l, its covers are Bruhat covers, and all right weak covers are covers of L. Let P be the poset of join-irreducibles of L and Φ(w) = {p in P: p <=_L w}; then |Φ(w)| = l(w), and Φ is an isomorphism from L to the lattice of lower sets of P. *Rhombus property* (Prop. 4.1 of the paper): if a, b cover u in L then a∨b covers a and b; dually for meets.

## 1. Cosets are intervals, and rank two determines everything

**Lemma 1.** Let W be a finite Coxeter group, K ⊆ S, u in W^K (minimal in uW_K). For a middle order L, uW_K is the interval [u, u w_0(K)] of L, and x -> ux transports L restricted to uW_K to a middle order L_u on W_K.

*Proof.* If u <=_L x <=_L u w_0(K) then the same holds in Bruhat order; the projection W -> W^K preserves Bruhat order, so the projection of x is u and x is in uW_K. Conversely u <=_R ux <=_R u w_0(K) for x in W_K. So uW_K is an interval, hence a distributive lattice. ux <=_R uy iff x <=_R y. A cover ux -> uy of L is a Bruhat cover, so y = xr with r in W_K a reflection and l(y) = l(x)+1; so L_u is refined by the Bruhat order of W_K. ∎

**Lemma 2.** Let K = K_1 ⊔ {t} with t commuting with K_1, and L a middle order on W_K = W_{K_1} x {1,t}. Then for x, y in W_{K_1}: xt <=_L yt iff x <=_L y.

*Proof.* W_{K_1} is an interval from id (Lemma 1), so t is not <= w_0(K_1), and t is an atom. As |P| = l(w_0(K_1)) + 1, P = Φ(w_0(K_1)) ⊔ {t}. Since x, t <=_R xt, Φ(xt) contains Φ(x) ∪ {t}, and sizes agree. ∎

**Lemma 3.** Let L, L' be middle orders on W with the same restriction to every coset uW_K with |K| = 2. Then L = L'.

*Proof.* For a weak cover e = (x, xs) let λ(e) be the element of Φ(xs) \ Φ(x). For an interval [u,v] of the lattice of lower sets of P, the interval is the lattice of lower sets of Φ(v)\Φ(u), and the labels λ of covers inside it are its own join-irreducibles. So for two weak covers inside one coset uW_K, whether their labels agree depends only on the restriction of L to that coset. Fix a maximal weak chain C from id to w_0. Any other one C' is reached from C by braid moves (Matsumoto-Tits), each replacing one weak chain of a coset uW_K, |K|=2, from u to u w_0(K), by the other; both carry the label set Φ(u w_0(K)) \ Φ(u), and the matching of equal labels is determined by L on this coset. Hence there is a bijection π from the steps of C' to the steps of C, depending only on the rank-two restrictions, such that matched steps have equal labels. For w in W choose C' through w: the set σ(w) of steps of C whose label is in Φ(w) is π(first l(w) steps of C'), the same for L and L'. Labels along C are distinct, so v <=_L w iff σ(v) ⊆ σ(w), and the same for L'. ∎

## 2. The datum of a middle order on B_n

Middle orders on A_2: two. For values a<b<c in three consecutive positions, a middle order contains exactly one of the strict edges (acb -> bca) ("c is jumped", H) and (bac -> cab) ("a is jumped", L).
Middle orders on B_2: four (enumeration; also in the paper), distinguished by their strict edges. For last two positions with absolute values a<b two of them are

* g = **block**: strict edges (-b,a) -> (-a,b) and (a,-b) -> (b,-a);
* g = **split**: strict edges (-a,-b) -> (a,-b) and (-a,b) -> (a,b).

The other two contain one strict edge of each of these: {(-b,a)->(-a,b), (-a,b)->(a,b)} and {(-a,-b)->(a,-b), (a,-b)->(b,-a)}.

**Lemma 4.** Let L be a middle order on B_n, n >= 3.
(a) For a signed triple a<b<c (distinct absolute values), the type H/L of L on a coset where a,b,c occupy three consecutive positions depends only on {a,b,c}. Call it f(a,b,c).
(b) For 0<a<b the order induced on a coset where ±a, ±b occupy the last two positions depends only on {a,b}. Call it g(a,b).

*Proof.* (a) For n = 3 there is one coset for each triple. Let n >= 4, and write the coset as w_1 [abc] w_2. The remaining letters can be rearranged arbitrarily by the following moves, each preserving the type: swapping adjacent letters inside w_1 or w_2, and negating the last letter of w_2 (w_2 nonempty): Lemma 2, applied in the coset of K_1 ⊔ {t}; moving a letter d from one side of the block to the other: the four positions form a coset of type A_3, and in each of the 5 middle orders of S_4 the types on d[abc] and [abc]d agree (check T1 in `verify.py`). Moving all letters to the right of the block, one can sort them and change signs there, so all arrangements are connected.
(b) The remaining letters are in positions 1..n-2. Adjacent swaps there commute with s_{n-1}, s_n: Lemma 2. Negating the letter x in position n-2: the last three positions form a coset of type B_3, and in each of the 8 middle orders of B_3 the restriction to the cosets x[..], -x[..] agree (check in `datum`). ∎

By Lemma 3, L is determined by its **datum** (f, g). For T ⊆ [n] let the datum restricted to T be f on signed triples and g on pairs with absolute values in T. By Lemma 1 applied to the last three positions (relabelling values monotonically), the restriction to a 3-subset is the datum of one of the 8 middle orders of B_3; and f restricted to the four triples in a signed 4-set with distinct absolute values is one of the 5 patterns coming from S_4.

**Lemma 5 (enumeration).** S_4 has 5 middle orders, B_3 has 8. (SAT enumeration of all edge sets between weak and Bruhat covers with the rhombus property; every solution was then checked to be a distributive lattice. This agrees with the paper.)

**Lemma 6 (table for B_3).** For the datum of a middle order on B_3 and 1=a<2=b<3=c, (g(a,c), g(b,c)) is (block, block), (split, block) or (split, split). Say the datum has *class* 0, 1, 2 respectively.

* Class 0 (2 orders): g(a,b) = block, and f is determined by f(-c,-b,-a).
* Class 1 (2 orders): g(a,b) = split; f(±a,b,c) = L, f(-c,-b,±a) = H, and f(-b,±a,c) = f(-c,±a,b) = χ where χ in {L,H} is the *chirality* of the order; both values occur.
* Class 2 (4 orders): f(±a,b,c) = f(-b,±a,c) = H, f(-c,±a,b) = f(-c,-b,±a) = L; g(a,b) is any of the 4 orders of B_2.

(Triples in increasing order; checked in `check_C`.)

**Lemma 7 (table for four values).** Call [4]-datum a pair (f,g) on {1,2,3,4} whose restrictions to the four 3-subsets are B_3-data and whose restrictions to the 16 signed 4-sets are S_4-patterns. There are 25. For each of them let μ = #{a<=3 : g(a,4) = split}. Then g(a,4) = split for a <= μ and g(a,4) = block for a > μ; every 3-subset T with t = #(T ∩ [μ]) <= 2 has class t; and all 3-subsets with t = 1 have the same chirality. (Checked in `check_C`; independently, the 25 middle orders of B_4 were enumerated and have 25 distinct data, though this is not used.)

**Proposition 8.** Let n >= 3, (f,g) the datum of a middle order on B_n, m = #{a<n : g(a,n) = split}. Then
1. g(a,n) = split for a <= m and block for m < a < n;
2. every 3-subset T of [n] with t = #(T ∩ [m]) <= 2 has class t;
3. all 3-subsets with exactly one element in [m] have the same chirality χ (when 1 <= m <= n-2).

*Proof.* n = 3 is Lemma 6. Let n >= 4. (1) follows from Lemma 6 for {a,b,n}: g(a,n) = block and g(b,n) = split with a<b does not occur. (2) If n in T this is Lemma 6 and (1). Otherwise apply Lemma 7 to T ∪ {n}; its μ is t. (3) For a <= m < b < c, Lemma 7 for {a,b,c,n} (if c<n) shows that {a,b,c} and {a,b,n} have the same chirality; for {a,b,n-1,n} (if b<n-1) that {a,b,n} and {a,n-1,n} do; for {1,a,n-1,n} (if a>1) that {a,n-1,n} and {1,n-1,n} do. In each case Lemma 7 applies with exactly the elements of [m] small. ∎

**Corollary 9.** Let L be a middle order on B_n, n >= 3, m as in Proposition 8, J = S \ {s_{n-m}}. Then L is determined by m, by χ (if 1 <= m <= n-2) and by L restricted to W_J.

*Proof.* By Lemma 3 it is enough to recover f and g. Let T = {a<b<c}, t = #(T ∩ [m]).
If t = 1, or t = 2, f on T is given by Lemma 6 from t and χ. If t = 0, f on T is determined by f(-c,-b,-a), which is seen in W_J: words of W_J begin with an arbitrary arrangement of the negative large values. If t = 3, f on T is seen in W_J: words of W_J end with an arbitrary signed arrangement of the small values. For a<b with b > m: if b = n, g(a,b) is given by m. If b < n, take T = {a,b,n}: it has class 1 if a <= m (so g(a,b) = split) and class 0 if a > m (g(a,b) = block). If b <= m, g(a,b) is seen in W_J at the last two positions. ∎

## 3. The two orders on ^JW

Let 1 <= k <= n, m = n-k. Elements of ^JW are type words t of length n in N,0,P with exactly m zeros.

**Order Q_L.** Let b_1<...<b_q be the positions of the N's in t (q <= k), and b_j = n+1 for q<j<=k. Delete the N's from t and let d_1<...<d_m be the positions of the zeros in the remaining word (of length n-q). Order type words by coordinatewise comparison of (b,d) in Z^{k+m}.

**Order Q_H.** Q_H is the image of Q_L under the exchange N <-> P, with the order reversed. Explicitly: e_1<..<e_p positions of the P's, e_j = n+1 for p<j<=k; delete the P's, d_i the positions of zeros; t <= t' iff all coordinates of t are >= those of t'.

**Lemma 10.** Q_L and Q_H are middle orders on ^JW.

*Proof.* Q_L. A type word is determined by (b,d), and the image is the set of integer vectors with 1 <= b_j <= n+1, d_i >= 1, d_i < d_{i+1}, and
 (α) b_j >= y implies b_{j+1} >= min(y+1, n+1);
 (β) d_m <= n-q, i.e. d_m >= m+r implies b_{k-r+1} >= n+1, for r = 1..k (and d_m <= n).
Each condition has the form "one coordinate >= x implies another coordinate >= y" (or is a bound on one coordinate), and such conditions are preserved by coordinatewise max and min. So Q_L is a sublattice of Z^{k+m}, hence distributive.
Weak covers inside ^JW are the moves N0 -> 0N, NP -> PN, 0P -> P0 on adjacent letters and N -> P at the last position. They raise exactly one coordinate by 1: some b_j in the first two (d does not change), some d_i in the third (b does not change), the last b_q from n to n+1 in the fourth (the word without N's gets a P appended). So weak <= Q_L. Every element of ^JW is reached from id by weak covers, so l(x) is the sum of the coordinates minus a constant. There is a maximal weak chain from the bottom to the top of ^JW; a chain with coordinate sum increasing by 1 at each step is maximal in Q_L; distributive lattices are graded; so every cover of Q_L raises one coordinate by 1. If b_j goes from y to y+1 <= n, then position y+1 is not N and the move is N0 -> 0N or NP -> PN; if b_j goes from n to n+1, the move is N -> P at the end; both are weak covers. If d_i goes up by 1, a zero and the next non-N letter P, with only N's in between, are exchanged: 0N..NP -> PN..N0. The order of the zeros, of the P's and of the N's does not change, so y = xr for the reflection r swapping two positions, and l(y) = l(x)+1: a Bruhat cover. So Q_L <= Bruhat.
Q_H: the exchange N <-> P is x -> w_0(J) x w_0 on ^JW, an anti-automorphism of the weak and of the Bruhat order. So Q_H is a middle order as well. ∎

**Lemma 11.** Let L_J be a middle order on W_J and Q any middle order on ^JW, k = n-m, n >= 3. Then M = L_J x Q is a middle order on B_n whose number from Proposition 8 is m, and M restricted to W_J is L_J. If 1 <= m <= n-2, the chirality of L_J x Q_L is L and that of L_J x Q_H is H.

*Proof.* M is a middle order by (6.1) of the paper. On W_J the second component is id, so M restricts to L_J. In M, if x, y have the same ^J-component and x_J -> y_J is a right weak cover, or the same J-component and ^Jx -> ^Jy is a cover of Q, then x -> y is a cover of M.
*Number.* Let a <= m. Consider x = (w,-a,-n), y = (w,a,-n). The type words agree, the N-readings agree, and the small word changes by negating its last letter: x_J -> y_J is a weak cover, so x -> y is a cover of M. It is a strict edge which is not in the order "block", so g(a,n) != block; by Lemma 6 g(a,n) = split. Let m < a < n, x = (w,-n,a), y = (w,-a,n). The types agree (NP), the small words agree, and the N-reading changes from ..,-n,-a,.. to ..,-a,-n,.. (adjacent, since -n is at position n-1 and -a is read at position n+1, the letters at positions n, n+2 being positive large). So x -> y is a cover of M, which is not in "split"; so g(a,n) = block. Hence the number is m.
*Chirality.* Let a in N-type, b small, c positive large with |a| != c, so a<b<c. For Q_L take x = w_1 b a c w_2, y = w_1 c a b w_2: types 0NP -> PN0. The letter a and the letter -c (in the right half of the full word) are read in the same order in x and y, and the small words agree, so x_J = y_J. In Q_L, one coordinate d_i goes up by 1: a cover. So (bac -> cab) is an edge and f(a,b,c) = L. This is f(-b',±a',c') or f(-c',±a',b') in the notation of Lemma 6, so χ = L. For Q_H take x = w_1 a c b w_2, y = w_1 b c a w_2: types NP0 -> 0PN; again x_J = y_J, and deleting P's gives N0 -> 0N, a cover of Q_H. So f(a,b,c) = H and χ = H. ∎

## 4. Proof of Theorem A and of the classification on ^JW

**Theorem A.** Let L be a middle order on B_n, n >= 3, with number m and chirality χ (if defined), J = S\{s_{n-m}} (0 <= m <= n-1, so this is a maximal parabolic). Let M = L|_{W_J} x Q_χ (Q_L if χ is not defined). By Lemma 11 M is a middle order with the same number, the same chirality and the same restriction to W_J as L. By Corollary 9, L = M. ∎

**Proposition 12.** For all n >= 1 and k, every middle order Q on ^JW, J = S\{s_k}, is Q_L or Q_H.

*Proof.* n >= 3: let L_J be any middle order on W_J (W_J has type A_{k-1} x B_m, and middle orders exist on both factors, for instance iterated products of the orders above and those of the paper). By Lemma 11 M = L_J x Q has number m and restriction L_J. By Corollary 9 M is equal to L_J x Q_L or L_J x Q_H, so Q = Q_L or Q_H. n = 1: ^JW = W has two elements. n = 2: ^JW is a 4-element chain in the weak order, so there is one order. ∎

## 5. Identification with the sorting orders (i) and (ii)

**Lemma 13.** Let Q be a middle order on X = ^JW, with join-irreducibles P and Φ as before. Let ω = s_1...s_N be a reduced word of ^Jw_0, c_i = s_1...s_i, and p_i the element of Φ(c_i)\Φ(c_{i-1}). Suppose for all i:
 (*) if u in X, u <=_Q c_{i-1}, us_i in X and us_i > u, then us_i <=_Q c_i;
 (**) if v in X, v <=_Q c_i and p_i in Φ(v), then v s_i in X and Φ(v s_i) = Φ(v) \ {p_i}.
Then the position set of the lexicographically first reduced subword of ω for w in X is {i : p_i in Φ(w)}. So Q is the ω-sorting order.

*Proof.* Write I(w) = {i : p_i in Φ(w)}; |I(w)| = l(w). By (**) applied from the largest index down, w is the product of the s_i, i in I(w), a reduced subword; and for each i, the product of the letters with index in I(w) ∩ [i-1] is the element u with I(u) = I(w) ∩ [i-1]. Let I' be the position set of the lexicographically first reduced subword for w and suppose I' != I = I(w). At the first difference let i be the entry of I'; then i is not in I, I ∩ [i-1] = I' ∩ [i-1], and with u as above us_i is a prefix of a reduced word of w. So us_i > u, us_i is in X (X is closed under prefixes), and us_i <=_Q w. Since Φ(u) ⊆ {p_1..p_{i-1}}, u <=_Q c_{i-1}, and by (*) I(us_i) ⊆ [i] ∩ I = I ∩ [i-1] = I(u), contradicting l(us_i) = l(u)+1. ∎

(By Definition 8.3 and the remark after it in the paper, the ^Jω-sorting order is computed in the suffix ^Jω.)

**Proposition 14.** Q_L is the sorting order of word (i), and Q_H is the sorting order of word (ii).

*Proof.* In both cases we list the chain c_i in coordinates and verify (*) and (**). A letter y<n acts on the letters of the type word at positions y, y+1; the letter n acts on the last letter.

*Word (i), Q_L.* Let 0 <= r <= k-1. Before the factor ϖ_{k,r+1} the chain is at P^r N^{k-r} 0^m, i.e. b = (r+1,..,k,(n+1)^r), d = (r+1,..,r+m). The factor acts in three phases: (A) letters y = k..n raise b_{k-r} from y to y+1; (B) letters y = k-1+i, i = m..1, raise d_i from r+i to r+i+1; (C) letters y = k-1..r+1 raise b_j, j = y-r, from y to y+1. The result is P^{r+1}N^{k-r-1}0^m. Let c = c_{i-1} and c' = c_i be the elements before and after the letter y.

(A) c: b = (r+1,..,k-1,y,(n+1)^r), d = (r+1,..,r+m); c' has y+1 in place of y.
(*) Let u <= c. If the letter of u at y is N, it is b_j with b_j = y >= k; since b_j <= k-1 for j < k-r, j >= k-r, and b_j may be raised to y+1 (c' has y+1 for j = k-r and n+1 for j > k-r). This includes y = n. If u has 0P at y,y+1, let the zero be the h-th and q the number of P's before it, so d_h = h+q. As b_{k-r} <= y <= n, u has at least k-r N's, so at most r P's, and q+1 <= r; the new d_h = h+q+1 <= r+h. Fine.
(**) Let v <= c' have b_{k-r} = y+1. If y<n, position y+1 is N; b_{k-r-1} <= k-1 < y, so position y is not N, and v s_y has b_{k-r} = y and is otherwise unchanged. If y = n, then b_{k-r} = n+1, exactly the k-r-1 first N's are present (they are at positions <= k-1), so the last letter is not N; the word without N's has length m+r+1 and d_m <= m+r, so its last letter, which is the last letter of v, is P. So v s_n turns it into N, b_{k-r} becomes n.

(B) y = k-1+i. c: b = (r+1,..,k-1,(n+1)^{r+1}), d_h = r+h for h <= i, d_h = r+h+1 for h > i; c' has d_i = r+i+1.
(*) Let u <= c. If position y of u is N, it is b_j with y >= k, so j >= k-r and c' has n+1 there: fine. If u has 0P at y,y+1, h-th zero, q P's before it, d_h = h+q becomes h+q+1. The N's b_1..b_{k-r-1} are at positions <= k-1 < y+1, hence before y; so y >= (k-r-1)+(h-1)+q+1 and h+q <= i+r. If h >= i, q+1 <= r+1, and h+q+1 <= r+h+1: fine. If h < i we need q <= r-1. We know q <= r from u <= c. If q = r, u has at least r+1 P's, so at most k-r-1 N's; then the N's are exactly b_1..b_{k-r-1}, all before y, and y = (k-r-1)+(h-1)+r+1 = k-1+h < k-1+i, a contradiction.
(**) Let v <= c' have d_i = r+i+1. Then d_m >= r+m+1, so by (β) v has at most k-r-1 N's, and since b_1..b_{k-r-1} <= k-1 it has exactly these. So for positions >= k, position minus (k-r-1) is the position in the word without N's: the i-th zero is at position k+i = y+1, and position y is position r+i in the word without N's. As d_{i-1} <= r+i-1, this is not a zero, so it is P. v s_y has d_i = r+i and is otherwise unchanged.

(C) y = j+r, 1 <= j <= k-r-1. c: b_h = h+r for h <= j, b_h = h+r+1 for j < h <= k-r-1, then n+1; d_h = r+h+1. c' has b_j = y+1.
(*) Let u <= c. If position y is N, it is b_h = y with h >= j since b_h <= h+r for h<=j; for h = j, c' allows y+1; for j < h <= k-r-1, c' has h+r+1 >= y+2; for larger h it has n+1. If u has 0P at y,y+1, with h and q as before, we need q <= r. We know h+q <= r+h+1. If q = r+1, the N's b_1,..,b_{j-1} are at positions <= y-1, so y >= (j-1)+(h-1)+(r+1)+1 = y+h, impossible. (y <= k-1 < n here.)
(**) Let v <= c' have b_j = y+1. Position y+1 is N, and b_{j-1} <= y-1, so position y is not N; v s_y has b_j = y and is otherwise unchanged.

*Word (ii), Q_H.* Here going up lowers coordinates. The factors ω_{k+i-1,i}, i = 1..m, act on words without P: letters y = k+i-1..i lower d_i from y+1 to y. The factors ω_{n,r+1}, r = 0..k-1: letters y = n..r+1 lower e_{r+1} from y+1 to y (for y = n this is N -> P at the end).

First part. c: d = (1,..,i-1,y+1,k+i+1,..,n), all e_j = n+1. (*) Let u <=_Q c. Then u has no P, so if us_y > u then u has N0 at y,y+1 (y <= n-1). If this is the h-th zero, d_h goes from y+1 to y. h > i is impossible since d_h >= k+h > y+1. For h = i, c' has y. For h < i, c' has d_h = h < i <= y. Fine. (**) Let v <=_Q c' have d_i = y. It has no P, and d_{i+1} >= k+i+1 > y+1, so it has 0N at y,y+1, and v s_y has d_i = y+1, otherwise unchanged.

Second part. c: d = (1,..,m), e = (1,..,r,y+1,n+1,..). (*) Let u <=_Q c. Moves N0 -> 0N change only some d_h, and d_h >= h always: fine. A move NP or 0P at y,y+1 lowers some e_h from y+1 to y; h <= r+1 since e_h = n+1 for h > r+1; for h = r+1 c' has y, for h <= r it has h <= r < y. For y = n, the last letter N becomes P: u has at most r P's because e_{r+1} = n+1, so the new P is e_h = n with h <= r+1, allowed by c' (e_h = h for h <= r, e_{r+1} = n). (**) Let v <=_Q c' have e_{r+1} = y. If y < n, position y is P, and position y+1 is not P as e_{r+2} = n+1; v s_y has e_{r+1} = y+1 and is otherwise unchanged. If y = n, the last letter is P and v s_n turns it into N, appending an N to the word without P's: d does not change and e_{r+1} = n+1. ∎

Propositions 12, 14 and Lemma 10 give Theorem B. For k = 1 and k = n the two orders coincide (no triple of type {N,0,P} with two large and one small value exists; also the quotient is minuscule); for 2 <= k <= n-1 they have different chirality, so they differ.

## 6. Checks

* `verify.py` (python-sat): enumerations for S_3, B_2, S_4, B_3, checks T1 and Lemma 4(b), Lemmas 6 and 7; and, as an independent test, the full enumeration of B_4 (25 orders, 25 distinct data, independent of position).
* `quotient.py`: for all n <= 6, k <= n: the coordinates of Q_L, Q_H are injective, their sum is length plus a constant, the image is closed under max and min (n <= 5), and the sorting order of (i) is Q_L, that of (ii) is Q_H (sorting position sets computed from the definition).
* The recursion μ(B_n) = Σ_k μ(A_{k-1}) μ(B_{n-k}) · (1 or 2) agrees with 4, 8, 25 for n = 2, 3, 4.

## 7. What remains uncertain

The finite computations are by SAT solver, not by a formally verified enumeration (the S_4 count is also Theorem 4.13 of the paper, the B_3 count is in Table 2). The Matsumoto-Tits theorem, the projection property of the Bruhat order and formula (6.1) are quoted. The argument has not been refereed and there is no Lean proof.

Prior work: `cloud/prior.py` and one web search found only the paper and a claimed proof for type D (kolinhuang0427/open-math-results, target schwob-2606.12129-conj8.7), which was read in part and is not used here. The GitHub search was rate-limited; Zenodo, the Palomar registry and the citation lists could not be opened.

## References

1. L. Schwob, arXiv:2606.12129v2 (2026).
2. A. Björner, F. Brenti, Combinatorics of Coxeter Groups, Springer 2005 (Matsumoto-Tits theorem; projections W -> W^K preserve Bruhat order).
3. D. Armstrong, The sorting order on a Coxeter group, J. Combin. Theory Ser. A 116 (2009).
