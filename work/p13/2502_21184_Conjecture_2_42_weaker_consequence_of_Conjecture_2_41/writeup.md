# Möbius function of S-dominant compositions: the two-valued case

Source: A. Khoroshkin, I. Makedonskyi, *Bubble sort and Howe duality for staircase matrices*,
arXiv:2502.21184v5, Conjecture 2.42 (consequence of Conjecture 2.41).

**Verdict: partial.** The conjecture is neither proved nor refuted here. Proved: it holds when the
partition, padded with zeros to length #S, has at most two distinct values (in particular for every
rectangular partition), for every arborescent S; and, for every partition, on every interval [a,b]
whose endpoints differ only in the placement of two consecutive values. Checked by computer:
the full conjecture for surjective v with m <= 8 (range and exception below).

## Statement

S is a finite poset with an injective order-reversing v: S -> {1<...<m} such that
v(s)<v(t)<v(r) and s > r (in S) imply t > r. For a partition λ, D_S(λ) is the set of compositions
d in Z_{>=0}^m whose nonzero entries form λ, with d_l = 0 for l not in v(S) and d_{v(s)} >= d_{v(t)}
whenever s > t. The order is the Bruhat order of S_m λ with the decreasing arrangement as minimum:
a <= b iff, for each n and each threshold c, #{i<=n : a_i >= c} >= #{i<=n : b_i >= c}.

**Conjecture 2.42.** The Möbius function of D_S(λ) takes values in {-1,0,1}.

For λ with distinct parts this is Corollary 2.34 of the paper. The paper says the general statement
was "verified in several specific cases".

*Reduction to surjective v.* Positions outside v(S) always carry 0. Deleting them does not change
the comparisons (for c>0 the counts at a deleted position repeat the previous ones). So we may take
v bijective, S = {1,...,m}, with λ padded by zeros to length m. Write [a_j, j] for the set of i with
i >= j in S; it is an interval of integers, and these intervals are nested or disjoint. Thus i is
strictly above j in S iff a_j <= i < j.

## Theorem

**Theorem A.** If λ padded to length m = #S has at most two distinct values, then the Möbius function
of D_S(λ) has values in {-1,0,1}.

**Theorem B.** Let λ be arbitrary with distinct values u_0>u_1>...>u_r (after padding), and let a<=b in
D_S(λ) have the same set of positions of entries >= u_c for every c except possibly one index j.
Then μ(a,b) is in {-1,0,1}.

### Set-up for Theorem A

One value is trivial. With two values u>w, u occurring N times, identify d with F = {i : d_i = u}.
Then D_S(λ) is the set P of N-element subsets F of {1,...,m} that are *up-sets*: j in F implies
[a_j,j] ⊂ F. Put f(n) = |F ∩ [1,n]|, f(0)=0. Then F <= G iff f(n) >= g(n) for all n.

**Lemma 1 (joins).** Any F,G in P have a join in P, with counting function h = min(f,g).

*Proof.* f and g have increments 0 or 1, hence so does h, and h(m)=N; so h counts an N-element set H.
Let n be in H, so h(n-1)=h(n)-1. One of the two functions, say f, satisfies f(n)=h(n) and f(n-1)=h(n-1):
if f(n)=h(n) but f(n-1)>h(n-1), then g(n-1)=h(n-1)=h(n)-1, so g(n)<=h(n), so g(n)=h(n), and g works.
Then n is in F, so [a_n,n] ⊂ F and f(i)=f(n)-(n-i) for a_n-1 <= i <= n. For these i,
h(i) <= f(i) and h(i) >= h(n)-(n-i) = f(i). So h=f there and [a_n,n] ⊂ H. Thus H is in P. It is
an upper bound, and any upper bound has counting function <= min(f,g). ∎

**Lemma 2 (exchange).** If F<G in P, there are l<l' with l in F, l' not in F, such that
H = F \ {l} ∪ {l'} is in P and F < H <= G. The function f-h is the indicator of [l,l').

*Proof.* Let D=f-g>=0. Let p be the least n with D(n)>0, and q the least n>p with D(n)=0 (it exists
since D(m)=0). Then p is in F\G, q is in G\F, and D>=1 on [p,q).

The j with p in [a_j,j] form a chain of S; let l be the largest integer among those lying in F (p is
one of them, so l>=p). No element of F is strictly below l in S, since it would also be below p and
be a larger integer. Let l' be the smallest integer of [a_q,q] not in F (q is one). Everything
strictly above l' in S lies in [a_q,l'), hence in F.

Since q is in G, [a_q,q] ⊂ G; as p is not in G and p<q, we get p<a_q. Next, l<a_q: if l>=q, then
a_l<=p<q<=l, so q is in [a_l,l] ⊂ F, false; if a_q<=l<q, then l is strictly above q in S, and l is
below or equal to p, so p is in [a_q,q], false. Hence p <= l < a_q <= l' <= q.

H is an up-set: if j is in H, j≠l', and l is in [a_j,j], then j≠l is in F and strictly below l, false;
so [a_j,j] ⊂ F\{l}. The elements strictly above l' are in F and are >= a_{l'} >= a_q > l, so they are
in H. Finally f-h is the indicator of [l,l') ⊂ [p,q), where D>=1, so F<H<=G. ∎

**Lemma 3 (signed interval covers).** Let U be a finite set of integers and (I_k), k in K, a finite
family of subsets of U, each of the form (integer interval) ∩ U. Then
c(U,I) = Σ (-1)^{|A|}, over the A ⊂ K with ∪_{k in A} I_k = U, is in {-1,0,1}.

*Proof.* Induction on |U|+|K|. If U is empty, all I_k are empty and c = 1 if K is empty, else 0.
Otherwise let u=min U and J={k : u in I_k}. If J is empty, c=0. If J={k}, then k is in every cover and
c(U,I) = -c(U\I_k, (I_i \ I_k)_{i≠k}); the new family again consists of traces of intervals on the new
ground set. If |J|>=2, choose k in J with max I_k largest, and k' another element of J. Both sets are
initial segments of U, so I_{k'} ⊂ I_k. Adding or removing k' is a sign-reversing involution on the
covers containing k, so these cancel, and c(U,I)=c(U,(I_i)_{i≠k}). ∎

### Proof of Theorem A

Let F<=G in P. By Lemma 1 the interval [F,G] is a finite join-semilattice with least element, hence a
lattice. Rota's cross-cut theorem gives μ(F,G) = Σ (-1)^{|A|} over the sets A of atoms of [F,G] whose
join is G (the empty join is F). If C is an atom of [F,G], Lemma 2 applied to F<C gives H with F<H<=C,
so H=C; hence the counting function of C is f minus the indicator of an interval I_C, and
I_C ⊂ U := {n : f(n)>g(n)} because C<=G. By Lemma 1 the join of A has counting function f minus the
indicator of ∪_{C in A} I_C. If f-g takes a value >=2, no A has join G and μ(F,G)=0. Otherwise f-g is
the indicator of U, the join of A is G iff the I_C, C in A, cover U, and μ(F,G)=c(U,(I_C)) is in
{-1,0,1} by Lemma 3. ∎

### Proof of Theorem B

For z in D_S(λ) let F_c(z) = {i : z_i >= u_c}. This is a chain of up-sets, and z<=z' iff the counting
functions satisfy f_c(z) >= f_c(z') for all c. If z is in [a,b] and c≠j, then f_c(a)=f_c(b) forces
F_c(z)=F_c(a). If j=r then F_r is everything and a=b. For j<r, put F_{-1}=∅,
R = F_{j+1}(a) \ F_{j-1}(a), and let S_R be the induced poset on R, numbered in increasing order.
Condition (2.2) passes to subsets, so S_R is again arborescent with bijective consistent
anti-linearization. The map z -> F_j(z) \ F_{j-1}(a) is a bijection from {z in D_S(λ) : F_c(z)=F_c(a)
for c≠j} to the up-sets of S_R of a fixed size: F_{j-1} ∪ G is an up-set of S contained in F_{j+1}
iff G is an up-set of S_R (elements of S above an element of R lie in F_{j+1}, so in R or F_{j-1}).
The counting functions differ by the fixed function f_{j-1}(a), and are constant between consecutive
elements of R after subtracting it, so the map is an order isomorphism onto a poset of Theorem A.
It carries [a,b] onto an interval, since [a,b] lies in its domain. ∎

## Computations

* `mobius.cpp` (g++ -O3 -march=native): recursion μ(a,b) = -Σ_{a<=z<b} μ(a,z) for all consistent
  forests on m nodes with v bijective (Catalan many) and all multiplicity patterns of λ (2^{m-1};
  a zero part is the same as a smallest value, so zero parts are covered).
  All values are in {-1,0,1}:

  | m | posets | comparable pairs |
  |---|---|---|
  | 3 | 20 | 61 |
  | 4 | 112 | 1,369 |
  | 5 | 672 | 43,350 |
  | 6 | 4,224 | 1,966,936 |
  | 7 | 27,456 | 123,045,661 |
  | 8 | 182,610 of 183,040 | 6,478,563,440 |

  For m=8, the run `mobius 8 5100` left out the 430 posets with more than 5100 elements.
* `twovalued.py`: compares the recursion with the interval-cover formula in the proof of Theorem A for
  all forests with m <= 9 and all N; it also asserts that atoms differ from the bottom by the indicator
  of an interval. No discrepancy.
* `alt.py` (uses `el.py`): an observation, not proved. Split one repeated value of λ into a
  single entry and the rest. The elements of the finer poset over a fixed a form a chain, and along that
  chain μ(·,b) had at most two nonzero values, of opposite signs, in every case with m <= 6. If this
  were true in general, the conjecture would follow from the regular case by merging values one at a
  time: by Rota's Galois-connection formula, applied to the monotone projection and its left adjoint,
  μ in the coarser poset is the sum of μ along that chain.
* `el.py` also tested the edge labellings by lexicographic keys in the two positions and two values
  exchanged (each with either sign, read upwards or downwards). None has a unique rising chain in every
  interval for all posets with m <= 4, so this family of labellings does not prove Conjecture 2.41.

## What remains open

Three or more distinct values with at least one repeated, for intervals not covered by Theorem B.
There D_S(λ) is not a lattice in general and the cross-cut argument does not apply.
No Lean formalization was attempted, because the conjecture itself is not settled.

## Prior art

The repository's tracker/GitHub lookup and two web searches showed only the source paper and its
predecessor arXiv:2411.03117. Zenodo, the Palomar registry and Semantic Scholar could not be opened.
Theorem A may be known in special cases (e.g. S an antichain, where it is the classical parabolic Bruhat
order); we did not find it stated for general S.

## References

* A. Khoroshkin, I. Makedonskyi, arXiv:2502.21184v5.
* G.-C. Rota, On the foundations of combinatorial theory I: theory of Möbius functions, 1964
  (cross-cut theorem; Galois connections).
