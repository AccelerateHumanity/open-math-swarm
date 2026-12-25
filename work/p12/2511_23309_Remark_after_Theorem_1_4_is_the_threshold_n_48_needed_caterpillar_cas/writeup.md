# Caterpillars are reconstructible from their m-decks for all n >= 6, m > n/2

**Source.** A. V. Kostochka, Z. Qu, M. Ritter, D. B. West, *Caterpillars with n vertices are reconstructible from
subgraphs with at most n/2+1 vertices*, arXiv:2511.23309v1. Theorem 1.4: for n >= 48 and m > n/2 every n-vertex
caterpillar is reconstructible from its m-deck. Remark after it: "It is still possible that when n >= 6 the conclusion of
Theorem 1.4 has no exceptions." and "The only one that relies on n >= 48 is Lemma 7.8; otherwise n >= 27 would suffice."

**Statement.** For all n >= 6 and n/2 < m <= n, every graph with the same m-deck as an n-vertex caterpillar G is
isomorphic to G.

**Verdict.** True (computer-assisted). For 6 <= n <= 34 by exhaustive search; for 35 <= n <= 47 by the method of the paper with
Lemma 7.8 replaced by a finite check and most other lemmas rechecked by independent programs; for n >= 48 it is Theorem 1.4 of the paper.
On the way we found gaps in the printed proofs of Lemmas 6.3, 6.4 and 7.8 (they also concern n >= 48); repairs are in Section 4.
Not formalized in Lean (`draft.lean` contains the statement only).

**What is used without reproving.** (i) [KNWZ, J. Graph Theory 109 (2025), Theorem 1.3 in the paper]: for m > n/2, n >= 6,
the m-deck tells whether the graph is acyclic, and it determines the degree list of an acyclic graph. (ii) For n >= 48, the paper's proof,
with the repairs below. For n >= 48 we read Sections 2, 3, 6, 7 and Lemma 8.2 closely, but Lemma 8.3 and Section 9 only in passing.

## 1. Reductions

The m-deck determines all smaller decks, so let m = floor(n/2)+1. The 2-deck gives the number of edges, so by (i) a graph H with the deck of
a caterpillar is a tree. For n >= 12 the 7-vertex spider is visible, so H is a caterpillar. For 6 <= n <= 11 `smalln.py`
compares the full decks of all trees: no caterpillar shares its deck with another tree. (For n = 6, 7 the program
also compares with all graphs; for n = 5 it finds the known exception.)

A caterpillar with r nonleaf vertices v_1..v_r is a sequence e_i = d(v_i)-2 >= 0, sum e_i = S := n-r-2, up to reversal
(an end vertex v_1 or v_r of degree d has d-1 = e+1 leaves). Throughout, B_{j:a,b} and B_{j,j':a,b,c} are the paper's batons and
tritons. A path ending at v_i with a-1 chosen further neighbours contributes C(e_i+1,a-1), an inner key vertex C(e_i,b-2). `testcounts.py`
tests these formulas against direct enumeration.

## 2. 6 <= n <= 34: exhaustive search

`brute.cpp` runs through all caterpillars. For each it computes 64-bit combinations (mod 2^64) of numbers of induced batons with
at most m vertices; when two agree it computes a combination of the numbers of *all* connected induced subgraphs with at most m vertices.
These numbers are functions of the deck, so different values prove different decks; nothing is probabilistic. Result: no two caterpillars agree
for 5 <= n <= 34 (logs `brute_27_34.log`; n <= 26 takes two seconds). Control: with floor(n/2) in place of m the expected
collisions appear for every n >= 6 tested.

## 3. 35 <= n <= 47

Low diameter, r <= (n-6)/2: Theorem 2.2 of the paper (no condition on n). So let r >= (n-5)/2; then S <= r+3 and S <= 24.
Write H = d_1-2 and E = d_3-2.

**3a. S <= 9.** Exhaustive search with `brute.cpp` for every n in 35..47 and r = n-11..n-3 (S = 1..9; S = 0 is the path): no collision
(`brute_smallS_35_47.log`).

**3b. At most three branch vertices (Section 9), and d_1 > d_2 >= (n-r-2)/2 with at least four (Lemma 8.3).** Exhaustive search
with `brutefew.cpp`, degree list by degree list, 27 <= n <= 47: no collision (`brutefew.log`).

From now on there are at least four branch vertices.

**3c. Short maximal batons** (Section 4 and Lemma 8.1). A baton of length j <= (r-1)/2 with key excesses p, q has j+p+q+3 vertices, so it fits in a card
if p+q <= K = floor((S-1)/2), for every n. `batons.cpp` goes through all degree lists with S <= 40 and at least four branch vertices and d_1 = d_2, or
d_1 > d_2 (with w_1 removed, since its batons are known). It searches for a nonzero difference of two multisets of
r-j pair types that respects the multiplicities (each vertex lies in at most two pairs) and is invisible in all counts with p+q <= K. There is none.
Hence all short maximal batons are determined (when d_1 > d_2: once those containing w_1 are known), and by Lemma 3.6 so are the level pairs.

**3d. Shorter maximal tritons** (length <= (r-4)/2). They fit in a card if the three excesses sum to at most floor(S/2)+1. `tritons.cpp` does the same search
for all lists with S <= 24 and d_1 = d_4 (Section 5), and with d_1 = d_3 > d_4 where the positions of the vertices with unique
degree d_4 > d_5 > ... are given (Theorem 6.5). No ambiguity. By Theorem 3.8 and Lemma 3.11 (valid for n >= 27) these
cases are done once the positions used in Section 6 are justified: Lemma 6.2 as printed, Lemmas 6.3 and 6.4 as repaired in 4a.
(In Lemma 3.11, last step, one compares the *number* of new copies of B_{r/2:a_0+1,b_0+1}, not only their presence:
the Type containing {a_1,b_1} has strictly more.)

**3e. d_1 = d_2 > d_3 >= d_4 >= 3** (Section 7). Cases 1, 2 and 4 (Lemmas 7.4, 7.5, 7.9) were rechecked by hand; their size estimates hold in the range needed.
(In the last variation in Lemma 7.4 the triton B_{i-j,j:2,3,d_3+1} fits if S >= 7; S = 6 is in 3a.) Case 3 is Lemma 7.8; it is replaced by the following.

In Lemma 7.5 one also needs b_2-h >= 1; this follows from b_2-b_1 > r/3-7/2 for all r >= 15 except when r = 16, b_1 = 1, b_2 = 3. There the
multiset of degrees at distance 1 from v_1 and v_3 is {d(v_2), d(v_2), d(v_4)}, so d(v_2) is known and the Climbing Lemma 7.3 finishes.
%LOCAL2%
*Case 3, 28 <= n <= 47.* The indices b_1 < min(b_2, r+1-b_2) are known. First find e(b_1-i) for 1 <= i < b_1. Known are:
the multiset of e at the positions b_1±i, b_2±i, the multiset at 2b_1, b_2±b_1 (short maximal batons at a vertex of degree d_1), the level pairs, and
for every card-size choice of s, t the numbers

- F_{s,t}: sum over c in {b_1,b_2} and both signs of C(e(c±i), t) C(e(c±b_1)+1, s)   [triton with key degree d_3+1 at an end, b_1+d_3+1+s+t vertices];
- G_{s,t}: sum of C(e(c±i)+1, s) C(e(c∓b_1)+1, t)   [key degree d_3+1 in the middle, i+b_1+d_3+s+t vertices],

with 1 <= s <= d_3-1 and t <= d_3-2 for F, t <= d_3-1 for G; terms leaving the spine are 0, and the key vertex of degree d_3+1 must be v_{b_1} or v_{b_2}.
Then, going inwards, find e(b_1+i) for b_1+i <= ceil((r-5)/2), using also the already known positions, and for i > b_1 the triton starting at c, passing
c±b_1 and ending at c±i. After that Lemma 3.11 applies. `local.cpp` runs through *all* (n,r,b_1,b_2,d_1,d_3,i) of Case 3
and all possible values at the at most seven positions involved, and checks that the data above determine the
wanted value. It does, for every parameter set with 28 <= n <= 47 (`local_28_47.log`). (For n = 27 this local data does not suffice in 10 parameter sets;
n = 27 is covered by Section 2.) So Lemma 7.8 holds for n >= 28 in place of n >= 48.

**3f. d_1 > d_2, d_2 <= (n-r-3)/2**: Lemma 8.2, rechecked by hand, no condition on n; with 3c for Lemma 8.1.

These cases are exhaustive, which settles 35 <= n <= 47.

## 4. Gaps in the printed proof, and repairs (all n)

**4a. Lemmas 6.3 and 6.4.** In Case 2 of Lemma 6.3 (a+b < f(w_4) < a+b+c, f(w_4) = a+b+c/2, w_2 and w_3 in opposite halves) the test
"is there a W_4-baton of length b+c/2" fails if a = 0, i.e. if w_1 is the central vertex: its distance to w_4 is b+c/2 on both sides.
Example: r = 25, maximum degree at positions 3, 13, 19, and w_4 at 5 or 21; the short W_4-batons have lengths 2, 8 in both cases.
*Repair.* Let w_1 be at s = (r+1)/2, w_2 at s+b, w_3 at s-b-c, c even. The only pair in W_3 at distance b is {w_1,w_2}, so the
copies of B_{b,c/2:d_4+1,d_4+1,2} number M(x+y), and those of B_{b,c/2:d_4+1,d_4+1,3} number M(C(x,2)+C(y,2)), where x = d(v_{s+b+c/2})-1 and y = d(v_{s-c/2})-1.
The first has b+c/2+2d_4+1 vertices. As b+c/2 <= (r-3)/2 and S >= 4d_4-5, it fits. The second fits if S >= 4d_4-3; then {x,y} is known, and
w_4 = v_{s+b+c/2} iff d_4-1 is in {x,y} (the position s-c/2 has another depth than w_4 and w_1,w_2,w_3). If S = 4d_4-5, there is no fifth branch vertex and x+y is d_4 or 2.
If S = 4d_4-4, there is just one more, of degree 3, so d_4 >= 4, and x+y >= d_4 if w_4 is there and x+y <= 3 otherwise. So the first count decides.

Lemma 6.4 locates w_j from any located w_i, but gives nothing if w_i is the central vertex. This matters only if w_4 is central (and W_3 is not symmetric; otherwise place w_5 freely): then
w_5 must be located from W_3. Repeat the proof of Lemma 6.3 with d_5 for d_4. Now a > 0, so only the last subcase (c = 2a, f(w_5) = a+b/2, 2a+3b/2 >= r/2) needs a new look, where
H = B_{b/2+c,h:d_5,d_4+1,2} is smaller than before. A copy whose first key vertex is w_4 needs b/2+c = a+b, so b = 2a and 2a+3b/2 = 5a = f(w_3) <= (r-1)/2, a contradiction.
So the argument goes through, and w_5, not central, locates all later w_j.

`geom.py` checks by enumeration (Lemma 6.2 for 9 <= r <= 40, Lemma 6.3 for 9 <= r <= 28) that the short batons leave open only
the configurations treated in the paper and the one with a = 0 above.

**4b. Lemma 7.8, second part, n >= 48.** For the degrees d(v_{b_1+i}) the paper uses F'_{s,t} = B_{b_1,i:1+s,d_3+1,1+t} for i up to b_2-b_1 and s+t <= 6.
This need not fit in a card for any n (it has b_1+i+d_3+s+t vertices, and b_2 can be near 3r/4); also b_2 > (r+1)/2 does not follow for r <= 69.
*Repair.* By Lemma 3.11 and the level pairs, b_1+i <= (r-4)/2 is enough. Then F'_{s,t} fits if s+t <= S/2+2-E, where S >= 2H+E+1 >= 3E+3. Put
X_1,X_2,X_3 = e+1 at 2b_1, b_2-b_1, b_2+b_1, and Y_1,...,Y_4 = e+1 at b_1+i, b_2-i, b_2+i, b_1-i. The multisets {X_k} and {Y_k} are known, and
F'_{s,t} gives (up to a known factor) the sum of C(X,s)C(Y,t) over the pairs (X_1,Y_4), (X_2,Y_3), (X_3,Y_2), a pair with i >= b_1 or outside the spine being absent.

- *i = b_1*: s=t=1 gives 2X_2X_3, hence X_1 = Y_1.
- *i > b_1*: X_1 is known (found at step b_1) and the first pair is absent. s, t <= 2 suffices, and s+t = 4 <= S/2+2-E always holds (check E = 1, S >= 6; E >= 2, S >= 3E+3). If two pairs remain,
  the sums of XY and (XY)^2 give X_2Y_3X_3Y_2, hence Y_2Y_3, hence Y_1. If only one pair remains, F'_{1,1} = XY and the count with C(Y,2) give Y, and then Y_1.
- *i < b_1*: Y_4 is known. If b_2 = 2b_1, then X_1 = X_2 = H+1, X_3 is known, and X_2Y_3+X_3Y_2 and C(X_2,2)Y_3+C(X_3,2)Y_2 have determinant X_2X_3(X_3-X_2)/2, not 0, so Y_2, Y_3 and Y_1 follow.
  Otherwise no X is maximal. (If i = b_2-b_1, there is nothing to find.) If s, t <= min(3,E+1) all fit, the first three power sums of the XY give the product (Newton), hence Y_4Y_3Y_2, hence Y_1.
  They fit except possibly for (E,S) in {(2,9),(2,10),(2,11),(3,12),(3,13),(4,15)}, where s+t <= 4,4,4,5,5,5 fits. A check of all X_k, Y_k in 1..E+1 (program below) shows that these counts still determine Y_1.

In the first part of Lemma 7.8 one should use s <= d_3-1 and t <= d_3-2 only, so that the key vertex of degree d_3+1 is unambiguous. The larger binomials vanish at all positions except those of v_{b_1}, v_{b_2}. These are at known places:
if b_2 = 2b_1, then x_1 = x_2 = H+1 and x_3 are known, and F_{1,1}, F_{2,1} give y_1+y_2 and y_3 (same determinant). If i = b_2-b_1, then y_1 = y_2 = H, and F_{1,1}, F_{2,1} give x_3(H-y_3) and C(x_3,2)(H-y_3), hence x_3, y_3. Either way y_4 follows.
Otherwise the paper's argument applies.

```python
from itertools import product
from math import comb
for E,cap in((2,4),(3,5),(4,5)):
    M={}; bad=0
    for X in product(range(1,E+2),repeat=3):
        for Y in product(range(1,E+2),repeat=4):
            sig=(tuple(sorted(X)),tuple(sorted(Y)),Y[3])+tuple(comb(X[0],t)*comb(Y[3],s)+comb(X[1],t)*comb(Y[2],s)
                +comb(X[2],t)*comb(Y[1],s) for s in range(1,E+2) for t in range(1,E+2) if s+t<=cap)
            bad+= M.setdefault(sig,Y[0])!=Y[0]
    print(E,cap,"conflicts",bad)      # 0, 0, 0
```

## 5. Programs

`g++ -O2 -march=native X.cpp`, then: `brute n 1 99` (5 <= n <= 34); `brute n n-11 n-3` (35 <= n <= 47); `brutefew 27 47`; `batons 40`; `tritons 24`; `local 28 47`;
`python3 geom.py 40 28`; `python3 smalln.py`; `python3 testcounts.py`. Only hash *inequality* is used as evidence in brute/brutefew; in `local` a hash coincidence could only
produce a false alarm.

## 6. What remains uncertain

- The range 35..47 combines computation with a line-by-line reading of Theorem 2.2, Section 3, Lemmas 6.2, 7.2-7.5, 7.9, 8.2; no referee has seen it. Exhaustive search stops at n = 34.
- For n >= 48 the statement rests on the paper (a preprint) with the repairs of Section 4; Lemma 8.3 and Section 9 were not re-verified for n >= 48.
- Prior art: GitHub search was partly rate limited; Zenodo, Palomar and Semantic Scholar were not reachable. Web searches found no later work.

## References

- arXiv:2511.23309 (read). A. V. Kostochka, M. Nahvi, D. B. West, D. Zirlin, *Acyclic graphs with at least 2l+1 vertices are l-recognizable*, J. Graph Theory 109 (2025) 184-200 (cited as in the paper, not read).
- W. B. Giles, *Reconstructing trees from two-point deleted subtrees*, Discrete Math. 15 (1976) (not read). Z. Hunter, arXiv:2112.01094 (not read).
