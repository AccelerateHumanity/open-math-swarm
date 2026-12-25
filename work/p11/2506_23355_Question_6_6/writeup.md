# Question 6.6 of "Ordered set partition posets": the poset is shellable (in fact CL-shellable)

**Source.** Bruce E. Sagan, Sheila Sundaram, *Ordered set partition posets*, arXiv:2506.23355v3, Section 6, Question 6.6.

**Statement.** Let d >= 1 and n = dm+1 with m >= 0. Let P = P(n,d) consist of a new minimum 0 together with all
ordered set partitions (B_1,...,B_k) of [n] with every |B_i| = 1 (mod d), where w <= y if y is obtained from w by
merging runs of consecutive blocks. Question 6.6: is P shellable?

**Answer.** Yes. P has a recursive atom ordering, hence is CL-shellable. One may order the atoms lexicographically as
permutations and order the atoms of the upper intervals recursively in any way that puts the required ones first.

**Relation to the paper.** The paper shows that, for n=7 and d=2, condition (R1) fails if the lexicographic order is
*also* imposed on the atoms of the intervals [a,1]. The definition of a recursive atom ordering allows a different
order in each interval, and this freedom removes the obstruction. The atom order itself is the paper's.

## Proof

Definition (Bjorner-Wachs, as in the paper). An order a_1,...,a_t of the atoms of a graded bounded poset is a
recursive atom ordering (RAO) if

* (R1) for all j, [a_j,1] has an RAO in which the atoms covering some a_i with i<j come first;
* (R2) if i<k and a_i,a_k < y, there are j<k and x <= y such that x covers a_j and a_k.

**Covers.** Let w != 0 have k blocks. A union of j consecutive blocks has size = j (mod d), so y >= w means that y
merges runs whose lengths are = 1 (mod d). The covers of w are therefore obtained by merging one *window* of d+1
consecutive blocks: a longer run, of length 1+ed with e >= 2, can be merged through such a window first. The atoms
of P are the permutations of [n] (all blocks singletons).

**Lemma 1.** Let w != 0, let u != v cover w, and let u,v <= y. Then some z <= y covers both u and v.

*Proof.* Let u, v merge the windows I != J of block positions of w.
If I and J are disjoint, let z merge both; z <= y, since each window lies in a run merged by y.
If I and J meet, both lie in one run R of y (runs of y are disjoint and each window lies in one). The union of I and J is an
interval with at least d+2 and at most 2d+1 positions. As |R| = 1 (mod d) and |R| >= d+2, we have |R| >= 2d+1. So there is an
interval K of exactly 2d+1 positions with I u J in K in R. Let z merge K. After merging I, the set K has d+1 blocks left, so z
covers u; likewise z covers v; and z <= y, because the parts of R on the two sides of K consist of single blocks, which y merges. QED

**Lemma 2** (a case of Bjorner-Wachs, totally semimodular posets). For w != 0, every ordering of the atoms of [w,1] is an RAO.

*Proof.* Induction on the length of [w,1]. (R2) holds for any order by Lemma 1, with j=i. For (R1), by induction every order of
the atoms of [a_j,1] is an RAO, in particular one that puts the prescribed atoms first. QED

**Theorem.** The lexicographic order on permutations is an RAO of P.

*Proof.* (R1) is Lemma 2. For (R2), let s <_lex t be permutations below y. Let p be the first position where they differ, so
s(p) < t(p), and let q be the position of s(p) in t. Since s and t agree before p, q > p. Since t(q) < t(p), there is a descent
t(r) > t(r+1) with p <= r < q.

Claim: positions r and r+1 of t lie in the same block of y. Otherwise y has a block boundary after position r, and the set of the
first r values is the same for s and t (it is a union of blocks of y). But s(p) is among the first r values of s, as p <= r, and not
among those of t, as q > r. Contradiction.

The block of y containing positions r and r+1 has size = 1 (mod d) and at least 2, hence at least d+1. Choose a window W of d+1
positions inside it that contains r and r+1. Let x be obtained from t by merging W; then x covers t and x <= y. Let t' be t with the
entries in positions r, r+1 exchanged. Then t' <_lex t, and merging W in t' also gives x, so x covers t'. This is (R2). QED

By Bjorner-Wachs (1983), an RAO gives CL-shellability, so P is shellable and Cohen-Macaulay. For n=1 the poset is the chain 0<1.

## Formal proof

`solution.lean` proves the statement in Lean 4 with Mathlib, without using the Bjorner-Wachs theorems. Its statement is

    def Statement : Prop :=
      forall d n : Nat, 1 <= d -> 1 <= n -> n = 1 [MOD d] -> IsShellable (WithBot (OSP n d))

* `OSP n d`: lists of nonempty, pairwise disjoint subsets of `Fin n` covering it, with sizes = 1 mod d.
* `w <= w'`: the list of w can be cut into consecutive groups whose unions are the blocks of w'.
* `IsShellable`: all maximal chains have the same size, and there is a linear order on the maximal chains such that for F' < F
  there is G < F with F' n F in G n F and |F \ G| = 1.

This is shellability of the order complex of the whole bounded poset. It is equivalent to shellability of the order complex of the
proper part, since 0 and 1 belong to every maximal chain (removing them changes neither condition). The formal proof encodes an ordered
set partition by its set of prefix unions B_1 u ... u B_i. It establishes shellability only; CL-shellability is proved above on paper.

## Computer checks

`check.py` builds the maximal chains in the order given by the proof, with the free choices made at random (3 seeds each), and tests the
definition of a shelling literally for (n,d) = (3,1), (4,1), (3,2), (5,2), (4,3). The last pair satisfies 4 = 1 mod 3. It also tests
Lemma 1 and (R2) exhaustively for (5,1), (5,2), (7,2), (7,3); Lemma 1 is tested above one atom, which suffices by symmetry. All pass.

## Prior art and what remains uncertain

PRIORART

## References

* B. E. Sagan, S. Sundaram, Ordered set partition posets, arXiv:2506.23355 (read, v3).
* A. Bjorner, M. Wachs, On lexicographically shellable posets, Trans. Amer. Math. Soc. 277 (1983), 323-341 (cited from the paper
  and from memory; not reopened).
