# The Helly property for noncrossing parabolic cosets

**Source.** T. Douvropoulos, M. Josuat-Vergès, *Cluster parking functions*, arXiv:2402.03052v2, Conjecture 2.12
(also mentioned in Open problem 10.2).

**Statement.** W a finite real reflection group of rank n (not necessarily irreducible), c a standard Coxeter element,
NC the noncrossing partitions (l(π)+l(π⁻¹c)=l(c), l the reflection length), W_π = {w ∈ W : V^π ⊂ V^w},
PF = {wW_π : w ∈ W, π ∈ NC}. If k ≥ 3 and w_1W_{π_1},…,w_kW_{π_k} ∈ PF meet pairwise, then all k have a common element.
(The paper prints "1 ≤ i < j ≤ n"; k is meant.)

**Verdict.** Claimed proof, for all W. It uses the classification. Types A, B, D and I_2(m) are proved by hand for all ranks;
F4, H3, H4, E6, E7, E8 are finite exact computer checks after a reduction to triples of corank-1 parabolics
(`triples.cpp`). By Proposition 3.5 of the paper, the complexes CPF^(m)(W) and CPF^(m),+(W) are then flag.
The proof is not formalised in Lean and has not been refereed.

## 1. Reductions

**1.1 Reducible groups.** If W = W'×W'', then c, NC and PF are products, and a coset in PF is a box C'×C''. Boxes meet iff both
factors meet, so the Helly property for W' and W'' gives it for W. Assume W irreducible, n ≥ 2 (rank ≤ 1 is trivial).

**1.2 Corank 1 suffices** (Remark 2.13 of the paper). Let π ∈ NC and take a minimal factorisation c = t_1…t_n with π = t_1…t_r.
For j > r let π_j be the product with t_j omitted. Then π_j ∈ NC has corank 1. Its fixed line L_j is orthogonal to the roots of all
t_i, i ≠ j; the roots of t_1,…,t_n are independent (l(c)=n), so the L_j (j>r) are independent, orthogonal to the roots of
t_1,…,t_r, and span V^π. Hence W_π = ∩_{j>r} W_{π_j} and wW_π = ∩ wW_{π_j}. Replace each coset of a pairwise meeting family by
these larger cosets: the new family still meets pairwise, and has the same total intersection.

**1.3 Corank-1 lines.** For a simple reflection s_i let c_(i) be c with s_i omitted, and ω_i the fundamental weight. Then c_(i) ∈ NC,
W_{c_(i)} = W_{S∖s_i} is the stabiliser of ω_i, and c^k c_(i) c^{-k} ∈ NC has fixed line ℝc^kω_i. The corank-1 elements of NC are
the c t with t a reflection, so there are |T| of them, and π ↦ V^π is injective on NC. Hence, *whenever the lines ℝc^kω_i are |T|
in number, they are exactly the fixed lines of the corank-1 elements of NC, and each such element is some c^k c_(i) c^{-k}*. In
that case it is a standard Coxeter element of its own parabolic subgroup, being the image under conjugation by c^k of the standard
Coxeter element c_(i) of W_{S∖s_i}. The count is verified for every type below. Call these lines (or vectors on them)
*noncrossing*, and write W_a for the stabiliser of a vector a, W_{a,b} = W_a ∩ W_b.

All standard Coxeter elements of W are conjugate, and replacing c by gcg⁻¹ replaces PF by its image under right translation by g⁻¹,
so one choice of c is enough.

**1.4 Triples.** *Claim: the conjecture holds for all W if, for every irreducible W and all noncrossing vectors a, b, v,*

  (★) W_a v ∩ W_b v = W_{a,b} v.

First, (★) says that three pairwise meeting corank-1 cosets have a common element. Indeed translate so that 1 lies in the first two:
W_a, W_b, zW_v. Meeting pairwise means zv ∈ W_a v and zv ∈ W_b v. By (★) zv = sv with s ∈ W_{a,b}, and s ∈ W_a ∩ W_b ∩ zW_v.

Now use induction on the rank. Let C_1,…,C_k be pairwise meeting corank-1 cosets in W irreducible. Translate so that C_1 = W_{π_1}.
By (11) and Lemma 2.6 of the paper the sets C_1 ∩ C_i (i ≥ 2) belong to PF(W_{π_1}), formed with the Coxeter element π_1, which
is standard by 1.3. They meet pairwise because C_1 ∩ C_i ∩ C_j ≠ ∅ by the triple statement. By induction (and 1.1 for reducible
W_{π_1}) they have a common element. ∎

It remains to prove (★), or equivalently the triple statement, for each irreducible type. If two of a, b, v are proportional, it is trivial.

**Type I_2(m).** W_a = {1,s}, W_b = {1,s'} with s ≠ s', and W_av ∩ W_bv = {v,sv} ∩ {v,s'v}. If sv = s'v then the non-trivial rotation
s's fixes v ≠ 0, impossible. So the intersection is {v}. (All lines ℝc^kω_i: ω_1, ω_2 have orbits under the rotation c giving all m lines.)

## 2. The interval lemma, type A and type B

**Lemma 1 (step).** Let A_i, A_j, A_k be intervals of a finite linear order, not assumed distinct, and C_i, C_j, C_k finite sets with the
same sizes and the same pairwise intersection sizes. If A_i ∩ A_j ⊂ A_k then C_i ∩ C_j ⊂ C_k.

*Proof.* If A_i ∩ A_j = ∅ then C_i ∩ C_j = ∅. If A_i ⊂ A_k, then |C_i∩C_k| = |C_i|, so C_i ⊂ C_k; likewise for j. If
A_i ⊂ A_j, then A_i = A_i∩A_j ⊂ A_k, and likewise with i, j exchanged. In the remaining case write A_x = [l_x,r_x], with
l_i < l_j ≤ r_i < r_j. Then A_k ⊃ [l_j,r_i] and A_k contains neither A_i nor A_j, so l_k > l_i, r_k < r_j and
A_k ⊂ A_i ∪ A_j. Hence |A_k| = |A_k∩A_i| + |A_k∩A_j| − |A_i∩A_j|. On the other side
|C_k| ≥ |C_k ∩ (C_i∪C_j)| = |C_k∩C_i| + |C_k∩C_j| − |C_i∩C_j∩C_k|. So |C_i∩C_j∩C_k| ≥ |A_i∩A_j| = |C_i∩C_j|. ∎

**Lemma 2.** Under the same hypotheses for a family (A_i), (C_i), |∩_{i∈S}C_i| = |∩_{i∈S}A_i| for each nonempty S.

*Proof.* Let i ∈ S have the largest left end and j ∈ S the smallest right end (i = j allowed). Then ∩_S A = A_i∩A_j, which lies in
each A_k, k ∈ S. By Lemma 1, ∩_S C = C_i ∩ C_j. ∎

**Lemma 3 (circle).** Let X be a finite cyclically ordered set, A_i proper nonempty cyclic intervals of X, |Y| = |X|, C_i ⊂ Y with
|C_i| = |A_i| and |C_i∩C_j| = |A_i∩A_j|. Then corresponding atoms of the two set algebras (including the outer atom, the complement of
the union) have equal sizes.

*Proof.* Fix p ∈ X. Replace each A_i containing p by its complement, and the corresponding C_i by its complement. The hypotheses are
preserved and the atoms are only renamed. Now all A_i are intervals of the linear order X∖{p}. Use Lemma 2 and
inclusion–exclusion. ∎

**Type A_{n−1}.** W = S_n, c = (1 2 … n). The vectors c^kω_i correspond to the cyclic intervals A of size i, up to complement:
n(n−1)/2 = |T| lines. W_π is the stabiliser of A, and cosets are {σ : σ(A) = C}, |C| = |A|. If {σ(A_i)=C_i} and
{σ(A_j)=C_j} meet, then |C_i∩C_j| = |A_i∩A_j|. By Lemma 3 all atoms match, and any bijection matching atoms is a
common element. (This proves the Helly property directly for any k.)

**Type B_n.** W = permutations σ of X = {±1,…,±n} with σ(−x) = −σ(x); c is the cycle 1→2→…→n→−1→…→−n→1. Here
c^kω_i is proportional to e_A = Σ_{j∈A} e_j (e_{−j} = −e_j), A a cyclic interval of size i in the circle 1,…,n,−1,…,−n, 1 ≤ i ≤ n. Modulo
A ↔ −A this gives 2n·n/2 = n² = |T| lines. Cosets are {σ : σ(A)=C}, C ∩ −C = ∅. If two of them meet, the common σ also maps −A_i to −C_i.
So the families {±A_i}, {±C_i} satisfy Lemma 3, and atoms match. The antipodal map permutes the atoms compatibly on both sides. The only
atom it fixes is the outer one, as a point x in a fixed atom would be in A_i iff in −A_i, while these are disjoint. Choose bijections for one
atom of each antipodal pair, transport them by −1, and choose a bijection commuting with −1 on the outer atoms. This is a common element.

## 3. Type D_n, n ≥ 4

D_n ⊂ B_n is the subgroup with an even number of sign changes. For c = (s_{e1−e2} … s_{e(n−2)−e(n−1)}) s_{e(n−1)−e(n)} s_{e(n−1)+e(n)} we get
c: 1→2→…→n−1→−1→…→−(n−1)→1 and n→−n. Let Z be the circle 1,…,n−1,−1,…,−(n−1), of 2(n−1) points. The vectors c^kω_i are, up to
scale, e_A with

* A a cyclic interval of Z of size ≤ n−2 ("short"), or
* A = A° ∪ {n} or A° ∪ {−n}, with A° a cyclic interval of Z of size n−1 ("full"; both signs occur since both spin weights are used).

Modulo sign there are (n−1)(n−2) + 2(n−1) = n(n−1) = |T| lines. Let A_1, A_2, A_3 be such sets and C_1, C_2, C_3 signed sets
such that each pair (A_i,A_j) is mapped to (C_i,C_j) by an element of D_n. We must find σ ∈ D_n with σA_i = C_i for i = 1,2,3.

**3.1 It suffices to find σ in B_n.** If all A_i are short, the sign change of the coordinate n fixes all A_i; compose with it if necessary.
If some A_i is full, take j ≠ i and σ_1 ∈ D_n with σ_1A_i = C_i, σ_1A_j = C_j. Then σ_1⁻¹σ stabilises A_i. The stabiliser in B_n of a set
with one element from each pair ±m is conjugate to S_n, so it lies in D_n. Hence σ ∈ D_n.

**3.2 Counting.** Each coordinate m ∈ {1..n} has a class (ε_1,ε_2,ε_3) ∈ {0,+,−}³ modulo global sign, telling whether m or −m is in A_i.
Some σ ∈ B_n exists iff the class numbers N (for the A_i) and M (for the C_i) agree. The hypothesis says that N and M have
the same one- and two-index marginals. In particular |A_i|, |A_i ∩ ±A_j|, and the number of coordinates absent from both A_i and A_j are matched.

*(a) No full set.* It suffices to show |D_1∩D_2∩D_3| = |B_1∩B_2∩B_3| for B_i = ±A_i and D_i = ±C_i, for all choices of signs (the same for B_i and
D_i): with the marginals this gives all class numbers, the class 000 last from the total n. If the B_i miss a common point of Z, cut Z there and
apply Lemma 2. Otherwise B_1∪B_2∪B_3 = Z. The triple intersection of the B_i is then empty: if x were in it, the union of three intervals through x
of size ≤ n−2 would have at most 2(n−3)+1 < 2(n−1) points. Suppose D_1∩D_2∩D_3 ≠ ∅. For the signs of B (resp. D), give a coordinate the *deficit*
2 − (number of nonzero signs) + (number of pairs i<j with equal nonzero signs). Up to sign and order the deficits are: 000: 2, +00: 1, ++0: 1, +++: 2,
+−0: 0, ++−: 0. The total deficit depends only on marginals, so it is the same for B and D. For B each of the coordinates 1..n−1 has both signs
(since m and −m both lie in the union, and B_i∩−B_i = ∅), hence deficit 0; coordinate n has class 000. So the total is 2. For D the coordinate of a
point of the triple intersection uses the whole total 2, so there is no coordinate of class 000 or 00± for D, that is, every coordinate is in ±D_1 or
±D_2. But coordinate n is absent from both B_1 and B_2, contradicting equality of marginals.

*(b) Exactly one full set, A_1.* Coordinate n is absent from A_2 and A_3, so there is a coordinate m absent from C_2 and C_3. C_1 contains exactly one of
±m. Delete ±n and ±m. The sets A_1° , A_2, A_3 are cyclic intervals of Z of sizes ≤ n−1, C_1 loses one point, and no intersection |A_i∩±A_j| changes.
The argument for type B gives a bijection Z → X∖{±m} commuting with −1 and sending A_1° to C_1∖{±m}, A_2 to C_2, A_3 to C_3. Extend it by sending
the point of A_1 among ±n to the point of C_1 among ±m.

*(c) Exactly two full sets, A_1 = A, A_2 = B, and V = A_3 short.* Let x, y, z, w be the sizes of V∩A∩B, V∩−A∩−B, V∩A∩−B, V∩−A∩B, and x',y',z',w' the same for
the C_i. The marginals fix x+z, y+w, x+w, y+z, so x' = x+t, y' = y+t, z' = z−t, w' = w−t for an integer t. Let a be the number of coordinates where A and B
agree and d = n−a; these are the same for the C_i. The numbers of agreeing, resp. disagreeing, coordinates absent from V are a−x−y and d−z−w, and for the C_i
they are a−x−y−2t ≥ 0 and d−z−w+2t ≥ 0. If t = 0 all class numbers agree. The circle Z is the union of the consecutive intervals R_1, R_2, −R_1, −R_2 (some possibly
empty) with R_1 = A°∩B°, R_2 = A°∩−B° (or the same in the reverse direction).
 — If t < 0, then x' ≥ 0 and y' ≥ 0 give x,y ≥ 1, so the interval V meets R_1 and −R_1, and contains R_2 or −R_2. As V∩−V = ∅, z+w = |R_2|. Since
 d ≤ |R_2|+1 (coordinate n may count), d−z−w+2t ≤ 1−2 < 0, a contradiction.
 — If t > 0, then z,w ≥ 1, V contains R_1 or −R_1, x+y = |R_1|, a ≤ |R_1|+1, and a−x−y−2t ≤ 1−2 < 0, a contradiction.

*(d) Three full sets.* The classes are +++, ++−, +−+, −++. With a_ij the number of coordinates where A_i, A_j agree, a_12+a_13+a_23 = n + 2N(+++), and
N(++−) = a_12 − N(+++), etc. So the marginals determine N. ∎

(In (c) integrality matters: the coordinate n can contribute 1 to d−z−w, and only the step 2t excludes a second solution.)

## 4. Exceptional types

`triples.cpp` checks (★) with exact integer arithmetic (in ℤ[φ] for H3, H4). It
1. builds the positive roots, and the lines ℝc^kω_i; checks that there are |T| of them and that every c t fixes exactly one, all different
 (so 1.3 applies);
2. for v = ω_i, i = 1..n, enumerates the orbit Wω_i. This suffices because c permutes the noncrossing lines, and every noncrossing line contains some c^kω_i;
3. for each noncrossing a computes W_a v as an orbit of the group generated by the reflections fixing a (this is W_a, by Steinberg's theorem);
4. for each pair {a,b} compares |W_a v ∩ W_b v| with |W_{a,b} v|. As W_{a,b}v is contained in the intersection, equality of sizes is (★).

Compile with `g++ -O2 triples.cpp -o triples`, run `./triples E 8`, etc. Results (number of (v,{a,b}) checked, failures):

| type | checked | failures | | type | checked | failures |
|---|---|---|---|---|---|---|
| F4 | 1104 | 0 | | E6 | 3780 | 0 |
| H3 | 315 | 0 | | E7 | 13671 | 0 |
| H4 | 7080 | 0 | | E8 | 57120 | 0 |

The same program, as a test of Sections 2 and 3: A3, A5, B3, B4, B6, D4, D5, D6, D7, D8 (12320 for D8), no failures.

`brute.py` is an independent check from the definitions (all elements, reflection length by breadth-first search, W_π from V^π) that
W_π ∩ W_ρW_τ = (W_π∩W_ρ)(W_π∩W_τ) for *all* triples in NC, for A3, B3, A4, D4: no failure. As a control, it does find failures among arbitrary
corank-1 parabolic subgroups: 6, 72, 180, 1368 ordered triples. So the noncrossing hypothesis is needed.

## 5. What remains uncertain

* The exceptional types depend on the program (E8 was done by one program only).
* No Lean proof. `draft.lean` states the conjecture for finite reflection groups acting on a Euclidean space and proves the counting step of Lemma 1; the main
 theorem is left as `sorry`. A Lean proof along these lines would need the classification.
* Prior art: nothing found by arXiv number, by title, by authors or by content (web search extracts, GitHub, local trackers). Not reachable: Zenodo, the Palomar
 registry, Semantic Scholar.

## References

* T. Douvropoulos, M. Josuat-Vergès, Cluster parking functions, arXiv:2402.03052v2 (Section 2, Lemma 2.6, (11), Conjecture 2.12, Remark 2.13, Proposition 3.5).
* Facts used from the general theory and not reproved: l(w) = codim V^w (Carter); the pointwise stabiliser of a subspace is generated by its reflections (Steinberg);
 injectivity of π ↦ W_π on NC and W_π∩W_ρ noncrossing (Brady–Watt, as quoted in the paper); classification of finite reflection groups.
