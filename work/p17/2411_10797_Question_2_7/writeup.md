# Question 2.7 of arXiv:2411.10797: the answer is no (n = 20160)

**Source.** M.-S. Lazorec, *On two problems about order sequences of finite groups*, arXiv:2411.10797v1, Question 2.7.

**Definitions.** os(G) is the list of the orders of all elements of G in non-decreasing order. For |G| = |H|, os(G) dominates os(H)
if each entry of os(G) is at least the corresponding entry of os(H). This is a partial order on the set of order sequences of groups of order n.

**Question 2.7.** "Let n be a positive integer such that there exists a simple group G of order n. Is it true that os(G) is a minimal
element in the poset formed of the order sequences of all groups of order n with respect to the domination relation?"
(The paper states that this can be checked for A5, L2(7), A6, L2(8), L2(11), L2(13).)

**Verdict.** No. For n = 20160 and G = A8, os(A8) properly dominates os(PSL(3,4)).

**Credit.** The deciding fact is not new. P. J. Cameron and H. K. Dey, *On the order sequence of a group*, arXiv:2310.06516, record after
their Question 8.5 that "the ATLAS of Finite Groups shows that os(A8) dominates os(PSL(3,4))". That paper precedes Question 2.7 and is
cited by it. What is added here: the observation that this fact answers Question 2.7, a self-contained count, a Lean proof, and
the remark below on n = 20160.

## Proof

Both groups are simple of order 20160. Numbers of elements by order:

| order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 15 |
|---|---|---|---|---|---|---|---|---|
| A8 | 1 | 315 | 1232 | 3780 | 1344 | 5040 | 5760 | 2688 |
| PSL(3,4) | 1 | 315 | 2240 | 3780 | 8064 | 0 | 5760 | 0 |

Numbers of elements of order at most k:

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 to 14 | 15 |
|---|---|---|---|---|---|---|---|---|
| A8 | 1 | 316 | 1548 | 5328 | 6672 | 11712 | 17472 | 20160 |
| PSL(3,4) | 1 | 316 | 2556 | 6336 | 14400 | 14400 | 20160 | 20160 |

*Domination from counts.* If #{g in G : o(g) <= k} <= #{h in H : o(h) <= k} for all k, then os(G) dominates os(H). Otherwise, at some
position i the entry a of os(G) is smaller than the entry of os(H); then G has at least i elements of order <= a and H at most i-1.
The second table satisfies this, and the sequences differ (k = 3). So os(PSL(3,4)) lies strictly below os(A8), and os(A8) is not minimal.

*A8.* The even cycle types on 8 points, with class sizes 8!/(product of m^c c!): identity 1; 2^2 210; 2^4 105; 3 112; 3^2 1120;
4.2 2520; 4^2 1260; 5 1344; 3.2^2 1680; 6.2 3360; 7 5760; 5.3 2688. They sum to 20160; the order is the lcm of the cycle lengths.

*PSL(3,4).* Let A in SL(3,4), with trace t and sum s of principal 2-minors. In characteristic 2, Cayley-Hamilton gives A^3 = tA^2 + sA + 1.
- t = s = 0: A^3 = 1. There are 6720 such matrices.
- t != 0 and s = t^2: the characteristic polynomial is (x - t)^3, so A^4 = t^4. There are 948 of these with A^2 scalar (3 of them scalar), and 11340 others.
- t, s != 0 and s != t^2: reducing powers by the relation gives A^5 scalar. There are 24192.
- exactly one of t, s is 0: in the same way A^7 is scalar. There are 17280.

The numbers come from an enumeration of all 60480 matrices (`counts.py`; in Lean, by the kernel). They sum to 60480. The centre has order 3,
so dividing by 3 gives the table. For domination only the inequality "order at most the stated exponent" is needed. QED

## Verification

- `solution.lean`: complete Lean 4 / Mathlib proof of the negation of the statement, accepted by the project's checker
  (id `own_arXiv_2411_10797_Question_2_7_eea786de`; axioms propext, Classical.choice, Quot.sound). It uses Mathlib's simplicity of A8,
  builds PSL(3,4) as SL(3,K) modulo its centre over an explicit four-element field K, and does the matrix count in the kernel.
  Simplicity of PSL(3,4) is not needed: it only has to be a group of order 20160.
- `counts.py`: independent enumeration of both groups by brute force, and an entry-by-entry comparison of the two sequences.

## Remark: a weaker reading holds at n = 20160

One could ask only that *some* simple group of order n has a minimal order sequence. For n = 20160 this is true: **os(PSL(3,4)) is minimal.**
This remark is not formalized; it uses the list of simple groups of order dividing 20160 (A5, L2(7), A6, L2(8), A7, A8, PSL(3,4)).

Let |H| = 20160 = 2^6 3^2 5 7 with os(PSL(3,4)) dominating os(H). Then every element of H has order at most 7; in particular there are none of order 10, 14, 15 or 35.
1. H is not solvable, since a Hall {5,7}-subgroup would be cyclic of order 35.
2. Let R be the solvable radical. If p in {5,7} divides |R|, then a Sylow p-subgroup P of H lies in R and has order p. It is its own centralizer
   (element orders are at most 7), so N_H(P) is solvable. By the Frattini argument H = R N_H(P), so H/R, and hence H, is solvable, a contradiction. So |R| divides 2^6 3^2.
3. Let N be a minimal normal subgroup of H/R. It is a power of a nonabelian simple group; since 5 and 7 divide |H| only once, N is simple.
   If 7 does not divide |N|, then N is A5 or A6 and 7 does not divide |Aut N|, so an element of order 7 of H/R centralizes N and H has an element of order divisible by 14.
   If 5 does not divide |N|, then N is L2(7) or L2(8) and 5 does not divide |Aut N|, so H has an element of order divisible by 10. Both are impossible, so N is A7, A8 or PSL(3,4).
4. Suppose N = A7. The centralizer of N in H/R meets N trivially, so it is a normal subgroup of order dividing 8, hence trivial. So H/R is A7 or S7. S7 has
   elements of order 10, so H/R = A7 and |R| = 8. A Sylow 7-subgroup P acts on R without nontrivial fixed points, so it permutes the 7 nonidentity
   elements transitively and R is elementary abelian. H acts on R through GL(3,2), of order 168, with R in the kernel; A7 is simple of order 2520, so the action is
   trivial and P centralizes R, a contradiction.
5. So H is A8 or PSL(3,4). A8 has elements of order 15, so H = PSL(3,4). QED

## What remains open

- Whether every n that is the order of a simple group has *some* simple group of order n with minimal order sequence.
- Whether os(G) is minimal when G is the only simple group of its order.

## Prior art

arXiv:2411.10797 and arXiv:2310.06516 were read. Web searches found no published answer to Question 2.7.
Not searched, because blocked: Zenodo, the Palomar registry, citation lists. GitHub issue searches were partly refused by a rate limit.
The published version (J. Algebraic Combin., doi 10.1007/s10801-025-01451-1) could not be opened, so it was not checked whether the question is worded differently there.

## References

- M.-S. Lazorec, arXiv:2411.10797.
- P. J. Cameron, H. K. Dey, arXiv:2310.06516 (Section 8).
- J. H. Conway et al., *ATLAS of Finite Groups* (as cited by Cameron and Dey; not opened).
