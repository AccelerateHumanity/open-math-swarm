# Reducts of (Z,<): every reduct is definable from successor or defines |x-y| = 1

**Source.** A. L. Semenov, S. F. Soprunov, *On a lattice of relational spaces (reducts) for the order of integers*, arXiv:2411.18181, Section 5, open problems 1 and 3.

**Verdict.** Claimed proof (human-readable, not checked in Lean) of the dichotomy below. It answers problem 3 completely, and, together with the Main Theorem of the paper, problem 1. Problem 2 (spaces between the 1-neighborhood and <) stays open.

## 0. Statement

A *space* is a set of relations on Z, definable without parameters in (Z,<), closed under first-order definability. For n >= 1 write

- `+n`: the space of y = x+n;
- `D_n`: distance n, |x-y| = n;
- `A_n`: n-codirection, x-y = z-t and |x-y| = n;
- `N = D_1`: the 1-neighborhood. `=`: the space of equality.

**Theorem A.** Let R be a space. Then either R contains N, or R is one of `=`, `+n`, `D_n`, `A_n` (n >= 1). In particular every reduct of (Z,<) is definable in (Z,x+1) or defines |x-y| = 1.

**Corollary 1 (problem 3).** The spaces not comparable to N are exactly `+n` and `A_n` with n >= 2.

**Corollary 2 (problem 1).** The spaces containing `A_n` are exactly `A_k` and `+k` for the divisors k of n, and the four spaces of separation, betweenness, cycle and order. (This uses the paper's Main Theorem for the spaces above `A_1`.)

On the wording. Problem 3 says of elements not comparable to N: "We do not know of any such element". Read literally, `+2` is one, already by the authors' classification for (Z,x+1). The meaningful question is whether there are others besides those definable in (Z,x+1); Theorem A says no. That reading is ours, not the authors'.

## 1. Setting

M = Q x Z with the lexicographic order. The sets {q} x Z are the *verticals*. M is a countable saturated elementary extension of (Z,<). A *shift* is an automorphism of (M,<). For a vertical v let t_v be the shift that adds 1 on v and is the identity elsewhere.

*Boundary (quantifier elimination).* Th(Z,<) eliminates quantifiers in the language of the relations y-x >= k (k in Z). So for each formula f there is N_f such that f takes the same value on two tuples that have the same order and the same differences up to N_f (larger differences being only recorded as "larger").

Let R be a space, M_R the structure on M given by the relations of R, G = Aut(M_R). Then:

- G contains all shifts. M_R is countable and saturated (a reduct of a saturated structure), hence homogeneous: two finite tuples have the same R-type iff some element of G maps one to the other. A relation definable in (M,<) without parameters is in R iff G preserves it.
- acl_R(A) is the set of points with finite orbit under the pointwise stabilizer of the finite set A in G; an R-type over A that has a non-algebraic realization has infinitely many, and, by saturation, it has a realization outside any acl_<(B), B finite, B containing A.
- acl_<(A) is the union of the verticals that meet A. So acl_R(A) lies in that union.

*Definable sets.* Let B be the family of subsets of M definable in (M,<) with parameters, and B_R those definable in M_R with parameters. For E in B with parameters c, with N the boundary, points x, x' in the same cut of c and further than N from all of c are both in E or both out. Hence E is eventually constant at each end v^+, v^- of each vertical v; a vertical without parameters is entirely in or out; and if u < v < u' with no parameter on the verticals from u to u' other than v, then u is contained in or disjoint from E according to the value at v^-, and u' according to the value at v^+. Call v a *jump* of E if the values at v^- and v^+ differ. If E has no jump then all end values agree and E is finite or cofinite.

## 2. Algebraic closure

**Lemma 1.** For every finite A, acl_R(A) is the union of the acl_R(a), a in A.

*Proof.* Take a counterexample A = {b_1..b_m} with m minimal; m >= 2, and y in acl_R(A) outside all acl_R(b_i). No b_i is in acl_R(A \ {b_i}): otherwise acl_R(A) = acl_R(A \ {b_i}), and minimality applies. So b_i is not algebraic over b_1..b_(i-1), and we can choose successively a_i outside acl_<(a_1..a_(i-1)) with (a_1..a_i) of the same R-type as (b_1..b_i). So we may assume that the a_i lie on different verticals, with y in acl_R(a_1..a_m), y outside all acl_R(a_i). The point y lies on the vertical of one of them; renumber so that it is a_1.

As y is not in acl_R(a_1), there is y' with (a_1,y') of the R-type of (a_1,y) and y' not on the vertical of a_1. For j >= 2, a_j is outside acl_<(a_1,y,a_2..a_(j-1)), hence not R-algebraic over these points; so we can choose successively a_j' outside acl_<(a_1,y',a_2'..a_(j-1)') such that (a_1,y,a_2..a_m) and (a_1,y',a_2'..a_m') have the same R-type. Then y' is in acl_R(a_1,a_2'..a_m'), so y' lies on the vertical of a_1 or of some a_j'. Both are excluded. QED

**Lemma 2.** There is n >= 0 with acl_R(x) = x + nZ for all x (inside the vertical of x; n = 0 means acl_R(x) = {x}).

*Proof.* G contains the shifts, which are transitive on M, so H = {d : x+d in acl_R(x)} does not depend on x, and it is closed under addition. If d is in H, the G_x-orbit of x+d is x+F with F a finite set of integers, the same F for all x. The orbital of (x,x+d) is then {(a,a+f) : f in F}, so the G_(x+d)-orbit of x is x+d-F, finite, and -d is in H. So H is a subgroup of Z. QED

Call the sets x+nZ *classes*. G permutes them. Let n >= 1 and let t = the map z -> z+n on a class.

**Lemma 3.** Let n >= 1, let C, C' be classes and g in G with g(C) = C'. Then, after identifying C and C' with Z by increasing bijections, g restricted to C is x -> x+c or x -> -x+c.

*Proof.* Composing with a shift mapping C' to C increasingly we may take C' = C = Z. Let P be the group of permutations of C induced by the setwise stabilizer of C in G; it contains t(x) = x+1. By Lemma 2 the orbital of (x,x+1) gives a constant L with |p(x+1)-p(x)| <= L for all x in Z and p in P (note that P is closed under inverses).

(a) p maps each end of Z to one end: for large x, p(x) avoids [-L,L] and moves by steps of size at most L, so it keeps its sign. As p is surjective the two ends go to different ends. Let P_0 be the subgroup (index at most 2) preserving the ends.

(b) Let p be in P_0. If y > z and p(y) < p(z), then, going from y to +infinity by steps 1, p must pass p(z): there is y' >= y with |p(y')-p(z)| <= L, so |y'-z| <= L^2 by the bound for the inverse. So y-z <= L^2. Hence p maps {x >= z} onto a set that differs from {x >= p(z)} in at most 2L^2+1 points.

(c) For p in P_0 put i(p) = |U \ pU| - |pU \ U| for U = {x >= 0}; this is a homomorphism P_0 -> Z which can be computed with any set commensurable to U, and i(t) = 1. By (b), |i(p) - (p(z)-z)| <= 2L^2+1 for every z. So the kernel K of i has finite orbits. K is normal in P_0, so t permutes the K-orbits; hence {d : x+d in Kx} does not depend on x and is a finite subgroup of Z. So K = 1 and P_0 is generated by t.

(d) An element p of P outside P_0 normalizes P_0 = <t>, so p t p^(-1) = t or t^(-1), i.e. p(x+1) = p(x) +- 1 for all x with a constant sign; as p exchanges the ends, p(x) = -x+c. QED

## 3. Case A: every set in B_R is finite or cofinite

Over any finite A there is then exactly one non-algebraic R-type in one variable. With Lemma 1 this gives:

(*) If a_1..a_m lie in different acl_R-classes and so do b_1..b_m, some g in G maps a_i to b_i for all i.

**n = 0.** Then (*) says that G is highly transitive, so every relation of R is a union of equality types, and R is `=`.

**n >= 1.** By Lemma 3 each g in G has on each class a sign, 0 (increasing) or 1 (decreasing), in F_2. For a = (a_1..a_m) in different classes let S_m be the group of sign vectors on the classes of a_1..a_m of those g in G that fix a_1..a_m. Conjugating with elements given by (*) (F_2^m is commutative), S_m does not depend on a, and is invariant under Sym(m). For two such tuples a, b the sign vectors of the g with g(a) = b form a coset e(a,b) of S_m, and e(a,c) = e(a,b)+e(b,c). Also e(a,b) = 0 if some shift maps a to b.

*S_(m+1) projects onto S_m.* Let g fix a_1..a_m, and a_(m+1) in a further class. The points a_i, a_i+n (i <= m) are fixed by some h in G mapping g(a_(m+1)) to a_(m+1), because both points are non-algebraic over them. By Lemma 3, h is the identity on the classes of a_1..a_m, and hg has the same signs there as g.

*Claim.* For all m, a, b as above there is g in G with g(a_i) = b_i and all signs 0.

- S_1 = 0. A shift maps a_1 to b_1, so all signs of all elements of G are 0.
- S_1 = F_2, S_2 = {00,11}. For pairs in different classes, identify F_2^2/S_2 with F_2 by the sum of coordinates, fix a base pair and let f(a,b) = e(base,(a,b)). Then for every g in G the signs s_a, s_b on the classes of a, b satisfy s_a+s_b = f(a,b)+f(ga,gb). f is invariant under shifts, and f(b,a) = f(a,b)+k with a constant k. Suppose k = 1. Take a, b, c on verticals in the order a < b < c and g in G such that the verticals of the images are in the order gb < ga < gc. Then s_a+s_b = 1, s_a+s_c = 0, s_b+s_c = 0, and the sum gives 0 = 1. So k = 0, and f has a constant value c_0 on pairs on different verticals. If a, b are in different classes of one vertical and c is on another, map (a,b,c) to three different verticals: s_a+s_b = f(a,b)+c_0, s_a+s_c = 0 = s_b+s_c, so f(a,b) = c_0. So f is constant and every element of G has the same sign on all classes. If g maps a to b with all signs 1, compose with an element of G that fixes b_1 with sign 1 (S_1 = F_2) and, by the projection property, fixes all b_i: its signs are all 1.
- S_1 = F_2, S_2 = F_2^2. A Sym(m)-invariant subgroup of F_2^m is 0, <1..1>, the even vectors, or everything (a vector other than 0, 1..1 yields all e_i+e_j). Let m >= 3 and S_(m-1) = F_2^(m-1). By size S_m is the even subgroup or everything. If it is the even one, then each x in S_(m+1) has even sum over any m of its m+1 coordinates, so all coordinates are equal and S_(m+1) has at most 2 elements, but it maps onto S_m, which has 2^(m-1) >= 4. So S_m = F_2^m for all m, and any g with g(a) = b can be corrected.

These are all possibilities for S_2, which projects onto S_1 = F_2 and is symmetric.

*Consequence.* Let h be a permutation of M preserving y = x+n, and c a finite tuple. Choose one representative a_i in each class that meets c, and g in G with g(a_i) = h(a_i) and signs 0. Both g and h are increasing isometries on each of these classes, so g(c) = h(c). So every relation of R is preserved by h: Aut(M,+n) is contained in G. Hence R is contained in `+n`. Moreover:

- S_1 = 0: G = Aut(M,+n), R = `+n`.
- S_2 = {00,11}: every element of G has constant sign and both signs occur, so G is the group of `A_n`, and R = `A_n`.
- S_2 = F_2^2: with S_m = F_2^m for all m the same argument gives that G is the group of all permutations preserving |x-y| = n (for each finite tuple), so R = `D_n`.

(Conversely these spaces fall under Case A. This also reproves the authors' classification for (Z,x+1).)

## 4. Case B: some D in B_R is infinite and coinfinite

We show that G preserves |x-y| = 1; then N is in R.

By Section 1, D has a jump v. Write D = f(c,M) with f a formula of R and c a tuple of parameters of length r.

**n >= 1.** Suppose n = 0. By Lemma 1, acl_R(A) = A for all finite A. For k >= 1 let D_k = t_v^k(D) = f(t_v^k c, M). D and D_k differ only on v, and there by a finite set of at least k points (the numbers of points gained and lost differ by exactly k, as v is a jump). This finite set is definable in M_R over c and t_v^k c, so it lies in acl_R of these at most 2r points, which has at most 2r elements. For k > 2r this is a contradiction.

**Separation.** For verticals w != w' some E in B_R contains w and is disjoint from w'. Indeed choose verticals u < v < u' such that D has no parameter on the verticals from u to u' except on v. One of u, u' is contained in D and the other is disjoint from D. A shift maps {u,u'} to {w,w'}; use the image of D or its complement.

**G permutes the verticals.** Let C_1, C_2 be classes in the vertical v_0, and g in G. Then g(C_1), g(C_2) are classes. If they lay on different verticals w, w', take E as above; g^(-1)(E) is in B_R, contains C_1 and is disjoint from C_2, although it is eventually constant at the end v_0^+. Contradiction. So g(v_0) is contained in a vertical, and, by the same for g^(-1), equals it.

**Ends.** Let g(v_0) = w and let E in B_R have a jump at w (a shift of D). As g^(-1)(E) is eventually constant at v_0^+ and at v_0^-, g maps each end of v_0 to one end of w, in the sense that g(x) tends to w^+ or to w^- when x tends to v_0^+, and likewise for v_0^-; by surjectivity the two ends go to different ends.

**The group on v.** Let P be the group induced on v = Z by the setwise stabilizer of v in G, and P_0 the subgroup preserving the ends (index at most 2, normal). t = t_v is in P_0. By Lemma 3, applied to each class, p(x) = x + s(x mod n) for p in P_0. The index i(p) = |U \ pU| - |pU \ U|, U = {x >= 0}, is a homomorphism P_0 -> Z with i(t) = 1. Let K be its kernel and K' the subgroup of finite index of those elements of K that preserve each class. An element of K' has the form x -> x + n a_(x mod n) with integers a_j, and the index 0 means that the sum of the a_j is 0.

*K' is trivial.* Suppose k in K' is not the identity. Then the a_j are not all equal; let alpha_1 > alpha_2 be the two largest of the different values. Let k also denote an element of G inducing it. Replacing D by its complement, assume that D contains the end v^+ and not v^-. Let T be such that on v, D contains all x >= T and no x <= -T. For j >= 1, k^j(D) = f(k^j c, M). On the class of residue l, k^j(D) contains all x >= T + j n a_l and no x <= -T + j n a_l. Consider the interval I_j of v from T_1 + j n alpha_2 to -T_1 + j n alpha_1, where the constant T_1 exceeds T, the boundary of f and the absolute values of the parameters of c on v, by a margin larger than all of these together. The parameters k^j c on v are those of c on v moved by j n a_l for their residue l (k maps v to v, so no other parameter enters v), so none of them is in I_j or within the boundary of f of I_j. Hence all points of I_j are in the same cut and far from the parameters, and f(k^j c, x) is constant for x in I_j. But for j large I_j has length more than 2n, and it contains points of a residue with a_l = alpha_1, which are not in k^j(D), and of one with a_l = alpha_2, which are. Contradiction.

So K is finite. It is normal in P_0, so t permutes its orbits, and as in Lemma 3 (c) the set {d : x+d in Kx} is a finite subgroup of Z. So K = 1 and P_0 = <t>.

**End of the proof.** Every p in P normalizes P_0 = <t>, so p t p^(-1) = t^(+-1), that is p(x+1) = p(x) +- 1. If g in G maps v_0 to w, compose with shifts to get an element of P; so g maps neighbours on v_0 to neighbours. The same holds for g^(-1). So G preserves |x-y| = 1. QED

## 5. Corollaries

**Problem 3.** By Theorem A a space not containing N is `=`, `+n`, `D_n` or `A_n`. `=` and `D_n` are contained in N. Let n >= 2. `+n` and `A_n` do not contain N: moving by n only the points of one class, on one vertical, preserves both and destroys a neighbour pair. N contains neither: reversing one single vertical preserves N but neither y = x+n nor `A_n`. For n = 1 both contain N. So the spaces not comparable to N are exactly `+n`, `A_n`, n >= 2.

**Problem 1.** Let R contain `A_n`. If R does not contain N, it is `+k`, `D_k` or `A_k`. `D_k` does not contain `A_n` (reverse all verticals but one; this preserves D_k). If k does not divide n, then moving one class mod k by k preserves `+k` and `A_k`, but not `A_n`, as x and x+n are in different classes. If k divides n, y-x = +-n means that y is reached from x by n/k steps of length k in one direction, and so `A_n` is in `A_k` and in `+k`. If R contains N and `A_n`, then each element of G permutes the verticals, preserving or reversing each, and by `A_n` it preserves all of them or reverses all; so R contains `A_1`. By the Main Theorem of the paper, R is then one of `A_1`, `+1`, separation, betweenness, cycle, order. (The first two are the case k = 1.) So there are 2 tau(n) + 4 spaces containing `A_n`, tau(n) being the number of divisors of n.

We re-derived the Main Theorem as follows. Let G be the group of a space containing `A_1`, G_+ its subgroup of elements increasing on all verticals. G_+ is the group of the space generated by R and `+1`. The closure in Sym(Q) of the group induced by G_+ on the set of verticals is one of the five groups between Aut(Q,<) and Sym(Q). If it has an element reversing four points, Lemma 4(i) of the paper gives G_+ = Aut(M,+1); this covers betweenness, separation and Sym(Q). Otherwise it is the group of the order or of the cycle, and so G_+ is the group of the space of order or cycle, by approximation on finite tuples. If G != G_+, a decreasing element normalizes G_+, and Lemma 4(ii) excludes that it preserves the induced order (cycle), so it reverses it, and G is the group of betweenness (separation), or `A_1` if G_+ = Aut(M,+1). For Lemma 4(i) we checked that the block moves used there generate all permutations of the blocks (`check_signs.py`, and by hand: cutting cyclically into three groups and reversing them gives, with rotations, a transposition of neighbours).

## 6. Checks by computer

They are sanity checks, not part of the proof.

- `check_signs.py`: the invariant subgroups of F_2^m for m <= 6, that the even subgroup does not lift from m to m+1 for m = 3, 4, 5, and that the block moves generate Sym(n) for n <= 7.
- `check_cyclic.py`: a finite circular analogue of Case B. 400 random rotation-invariant ternary relations on Z/N, N = 17..20, given by differences up to 1 or 2 and the cyclic orientation, with dependence on the orientation at far triples. All 400 automorphism groups preserve |x-y| = 1. The control y = x+2 on Z/20 has the expected group of order 200.

## 7. What is uncertain

- No Lean proof. `draft.lean` contains the statement of the dichotomy (it compiles, with `sorry` for the proof) and a plan. The proof needs the saturated model Q x Z, quantifier elimination for it, and homogeneity.
- No independent reader has checked the argument.
- Corollary 2 depends on the paper's Main Theorem, which is re-derived in Section 5 only in outline. Theorem A and Corollary 1 do not depend on it.

## 8. Prior art

No classification of all reducts of (Z,<), and no statement of Theorem A, was found (lookup in GitHub and local trackers, several web searches). Not searched, because blocked here: Zenodo, the Palomar registry, Semantic Scholar; one GitHub content search was refused by the rate limit. Read in part, not in full: M. Bodirsky, B. Martin, A. Mottet, arXiv:1503.08572, and the paper arXiv:2610.21967 that revisits it. They classify reducts of (Z,<) up to homomorphic equivalence and primitive positive definability, for the complexity of constraint satisfaction. Theorem 6 of the former describes the automorphism groups of a restricted class (rank one, no finite-range endomorphism); the parts we read do not contain Theorem A.

## References

1. A. L. Semenov, S. F. Soprunov, arXiv:2411.18181 (read in full).
2. A. L. Semenov, S. F. Soprunov, Lattice of definability (of reducts) for integers with successor, Izv. Math. 85:6 (2021), 1257-1269 (known to us only through [1] and search extracts).
3. M. Bodirsky, B. Martin, A. Mottet, Discrete temporal constraint satisfaction problems, arXiv:1503.08572 (read in part).
4. Discrete Temporal CSPs et al., arXiv:2610.21967 (read in part).
5. P. J. Cameron, Transitivity of permutation groups on unordered sets, Math. Z. 148 (1976) (the five groups between Aut(Q,<) and Sym(Q); not opened, cited from memory).
