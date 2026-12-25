# The dual DP color function of K_n is not eventually polynomial (n >= 4)

**Source.** J. A. Mudrock, G. Sharbel, *On Polynomial Representations of Dual DP Color Functions*, arXiv:2407.04807, Question 5 (Discussiones Mathematicae Graph Theory).

**Question 5.** For each n >= 4, is it the case that there is no N and polynomial p(m) such that P\*_DP(K_n, m) = p(m) whenever m >= N?

Here P\*_DP(G, m) is the maximum number of proper colourings over all full m-fold covers of G. The paper proves the case n = 4 (Theorem 3).

**Verdict.** Yes, for every n >= 4. The complete proof below is also formalised in Lean 4 with Mathlib (`solution.lean`, accepted by the checker as `own_arXiv_2407_04807_Question_5_0714c34c`; axioms propext, Classical.choice, Quot.sound only).

## Setting

Write V for the vertex set of K_n and C for an m-element colour set. A full m-fold cover is a family of permutations s_ij of C with s_ji = s_ij^{-1} (i != j), and a colouring is a map f: V -> C with f(j) != s_ij(f(i)) for all i != j. Let P(s) be the number of colourings.

For a set A of edges, let c(A) be the number of components of (V, A), and let N_s(A) be the number of f with f(j) = s_ij(f(i)) for all ij in A. Inclusion-exclusion gives

P(s) = sum_A (-1)^|A| N_s(A).   (1)

**Ideal cover.** If m is even, let all s_ij be one fixed-point-free involution t. Then N(A) = I(A, m), where I(A, q) = q^{c(A)} if A is bipartite and 0 otherwise. Put

F(m) = sum_A (-1)^|A| I(A, m).

This is a polynomial in m, and P\*_DP(K_n, m) >= F(m) for all even m. (Explicitly F(m) = sum_k S(n,k) m(m-2)...(m-2k+2), with S the Stirling numbers of the second kind; this formula is not used.)

**Theorem.** Let K = 2^{n(n-1)/2} and M_0 = K(1 + n(4n^2+3)). If n >= 4, m > M_0 and m is odd, then P\*_DP(K_n, m) < F(m).

**The theorem answers the question.** Suppose P\*_DP(K_n, m) = p(m) for all m >= N. Then p - F is >= 0 at all large even integers and < 0 at all large odd integers. This is impossible, because a real polynomial is eventually of constant weak sign, and if it is constant it takes one value.

## Proof of the theorem

**Normalisation.** Replacing f(v) by g_v^{-1} f(v) replaces s_ij by g_j^{-1} s_ij g_i and keeps P(s). Fix distinct vertices 0, 1, 2, 3. With t = s_02^{-1} s_12 s_01, g_0 = t^{-1} and g_j = s_0j for j != 0, we may assume s_j0 = t for all j != 0 and s_12 = t.

**Defects.** Let T be the maximum, over ordered triples of distinct vertices a, b, c, of the number of colours fixed by going round the triangle a b c. Let D be the maximum, over ordered quadruples of distinct vertices, of the number of colours *not* fixed by going round the 4-cycle a b c d.

Call a colour x *good* if s_ij x = t x for all i != j, t t x = x and t x != x. If x is good, so is t x: s_ij(t x) = s_ij(s_ji x) = x = t(t x). Let r be the number of bad colours.

**Step 1: r <= (4n^2+3)(T+D).** Let d(p,q) be the number of colours where p and q differ. It satisfies the triangle inequality, and d(p^{-1}, q^{-1}) = d(p,q).

For distinct i, j, k != 0:

- the 4-cycle i j 0 k gives (A) d(s_ij, s_ik) <= D;
- the 4-cycle 0 i j k gives (B) d(s_ij, s_kj) <= D.

Next, d(t^{-1}, t) <= 3D. Indeed d(s_13, t) <= D by (A), so d(t^{-1}, s_31) <= D. Also d(s_31, s_32) <= D by (A), and d(s_32, s_12) <= D by (B).

It follows that d(s_ij, t) <= 4D for all i != j:

- s_0j = t^{-1} costs 3D, and s_i0 = t costs 0;
- s_i2 costs at most D by (B);
- s_1j costs at most D by (A);
- s_21 = t^{-1} costs 3D, and s_2j with j >= 3 costs at most D + 3D by (A) with s_21;
- any other s_ij costs at most D + D through s_i2.

Finally, going round the triangle 0 1 2 gives t t t^{-1} = t, so t has at most T fixed points. Summing over all ways to be bad, r <= 4n^2 D + 3D + T.

**Step 2: r >= 1 if m is odd.** If every colour is good, t is a fixed-point-free involution of an m-set, so m is even. Hence T + D >= 1 by Step 1.

**Step 3: general estimate.** For every A,

|N_s(A) - I(A, m)| <= n r m^{c(A)-1}.   (2)

- The maps counted by N_s(A) that use only good colours number exactly I(A, m-r), because t restricted to the good colours is a fixed-point-free involution and all s_ij agree with it there.
- A map counted by N_s(A) is determined by its values at one vertex of each component. So at most r m^{c(A)-1} of them take a bad colour at a given vertex, and at most n r m^{c(A)-1} take a bad colour somewhere.
- Also 0 <= m^c - (m-r)^c <= c r m^{c-1} and c <= n.

So N_s(A) - I(A, m) is a number in [0, n r m^{c(A)-1}] minus another number in the same interval.

**Step 4: edge sets of small rank.** Put Delta(A) = (-1)^|A| (N_s(A) - I(A, m)), so P(s) - F(m) = sum_A Delta(A). Every A falls under one of these cases.

1. *A is a forest.* Then N_s(A) = m^{c(A)} = I(A, m), so Delta(A) = 0.
2. *A is exactly a triangle abc.* Then Delta(A) = -(number of fixed colours round abc) m^{n-3} <= 0. For a triangle attaining T this is -T m^{n-3}.
3. *A is exactly a 4-cycle abcd.* Then Delta(A) = -(number of non-fixed colours round abcd) m^{n-4} <= 0. For a 4-cycle attaining D this is -D m^{n-4}.
4. *A properly contains a triangle abc.* An extra edge has an end outside {a,b,c}, so c(A) <= n-3. Also I(A, m) = 0, and N_s(A) <= T m^{c(A)-1} because f(a) must be fixed round the triangle. So Delta(A) <= T m^{n-4}.
5. *Otherwise* A contains a cycle, but no triangle, and is not a 4-cycle. Then c(A) <= n-4. This is clear if A has a cycle of length >= 5. If A has a 4-cycle, an extra edge is not a diagonal (that would give a triangle), so it has an end outside the 4-cycle. By (2), m Delta(A) <= n r m^{c(A)} <= n r m^{n-4}.

In all cases m Delta(A) <= m^{n-4}(T m + n r).

**Step 5: conclusion.** One triangle attains T and one 4-cycle attains D, and these are two different edge sets. Hence

m (P(s) - F(m)) <= m^{n-4} [ K(T m + n r) - T m^2 - D m ].

With r <= (4n^2+3)(T+D) and m >= K(1 + n(4n^2+3)) + 1, write k = n(4n^2+3). Then

- T m^2 >= T m (K + K k + 1) >= K T m + K k T + T,
- D m >= K k D + D.

So the bracket is at most -(T + D) < 0, and P(s) < F(m) for every full cover. QED

**By-product (proved here, not in the Lean file).** The parity of m was used only in Step 2. For even m > M_0 the same argument gives P(s) < F(m) whenever r >= 1, and P(s) = F(m) when r = 0. So P\*_DP(K_n, m) = F(m) for all even m > M_0, attained only by covers equivalent to the involution cover. This answers Question 4 of the paper affirmatively for all sufficiently large even m; it says nothing about small even m.

## Checks

`verify.py` compares F with direct counts for the involution cover (n = 4, 5, 6; m = 2, 4, 6) and with Theorem 3 of the paper for n = 4. It also runs a hill climb over covers of K_4 and K_5 for m <= 7. The best counts found equal F(m) for even m and are smaller for odd m; for K_4 the odd deficit is 3, as in Theorem 3. The hill climb is heuristic, only illustrates the statement, and is far below the threshold M_0.

## About the Lean statement

`DPCover`, `IsFold`, `IsFull`, `IsColoring` and `dualDP` transcribe the paper's definitions: a cover graph with a partition into lists, matchings between the lists of adjacent vertices, exactly m edges per matching for a full cover, and independent transversals. The number `dualDP G m` is the supremum in the natural numbers of the set of colouring counts. The proof shows for K_n that this set is nonempty and bounded, so it is a maximum. The polynomial p is allowed to have real coefficients.

## What remains uncertain

- Prior art: web searches and GitHub searches (the latter partly rate-limited) found no earlier answer. Zenodo, the Palomar registry and citation indexes could not be opened from this machine, so they were not searched.
- The threshold M_0 is not optimised, and no formula for odd m is given for n >= 5.

## References

- J. A. Mudrock, G. Sharbel, arXiv:2407.04807 (introduction, definitions and statements of results read; its proof of Theorem 3 is not used).
- H. Kaul, J. A. Mudrock, G. Sharma, *Shameful Inequalities for List and DP Coloring of Graphs*, arXiv:2412.16790 (consulted in part; it says that an explicit formula for P\*_DP(K_n, k) is open from n = 5 onwards).
