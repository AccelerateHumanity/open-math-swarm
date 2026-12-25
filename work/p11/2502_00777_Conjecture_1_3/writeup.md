# Hart–Rowley Conjecture 1.3 (involution length at most the rank) is false

**Source.** S. B. Hart, P. J. Rowley, *A note on involution prefixes in Coxeter groups*, arXiv:2502.00777v1, Conjecture 1.3.

**Verdict.** Disproved. The element `s1 s2 s1 s2 s0 s1 s2` of H3 (rank 3) has involution length 4, and `s0 s2 s1 s3 s2 s1 s0`
of F4 (rank 4) has involution length 5. The hypothesis of 1.3, Conjecture 1.2, is true, so the conditional statement itself fails.
All of this is checked in Lean (`solution.lean`, checker id `own_arXiv_2502_00777_Conjecture_1_3_c7f6661d`).

## Statement

(W,R) is a Coxeter system with length l. An element u is a *prefix* of w if w = uv with l(w) = l(u) + l(v).
IP(w) is the set of prefixes of order 2, and A(w) is the set of elements of IP(w) of maximal length.

- **Conjecture 1.2.** For W finite and w != 1, |A(w)| = 1. The element of A(w) is the ancestor a(w).
- **Ancestor decomposition.** w = a_1...a_k with a_i = a(a_i...a_k). The number k is the involution length (0 for w = 1).
- **Conjecture 1.3.** "Suppose Conjecture 1.2 holds, and let W be a finite Coxeter group. For each w in W, the involution
  length of w is at most the rank of W."

**Conflict with the paper.** Section 3 says that both conjectures were verified with Magma for all irreducible W of order below
100,000, naming H3, H4, F4 and E6. For 1.3 this is not correct in exactly those four cases (table below). The definitions were
re-read for this reason, and the examples below are short enough to check by hand. We do not know what the Magma program computed.

## Hand proof

A reduced word is *fully commutative* if all reduced words of the element arise from it by commuting adjacent letters.
Prefixes then correspond to order ideals of the heap, left descents are the minimal and right descents the maximal heap elements.
An involution u satisfies u = u^-1, so its left and right descent sets are equal.

### F4, with m(0,1)=3, m(1,2)=4, m(2,3)=3 and all other pairs commuting

w = 0 2 1 3 2 1 0. The heap has layers {0,2}, {1,3}, {2}, {1}, {0}. It is fully commutative: in every linear extension 1 and 3
lie between the two 2's, and 1, 2, 1 lie between the two 0's, so none of 010, 101, 232, 323, 1212, 2121 ever occurs as a factor.

| element | proper ideals and the full ideal, with (left; right) descents | ancestor |
|---|---|---|
| 0213210 | 0, 2, 02 are involutions; 23 (2;3), 021 (02;1), 023 (02;03), 0213 (02;13), 02132 (02;2), 021321 (02;1), all (02;0) | 02 |
| 13210 | 1, 3, 13 are involutions; 132 (13;2), 1321 (13;1), all (13;0) | 13 |
| 210 | 2 is an involution; 21 (2;1), 210 (2;0) | 2 |
| 10 | 1 is an involution; 10 (1;0) | 1 |
| 0 | 0 | 0 |

So w = (02)(13)(2)(1)(0) and its involution length is 5 > 4.

### H3, with m(0,1)=3, m(1,2)=5, m(0,2)=2

w = 1 2 1 2 0 1 2. Its only reduced words are 1212012 and 1210212, since neither contains 010, 101, 12121 or 21212 and the only
possible commutation exchanges the adjacent 2 and 0.

- Prefixes of w: 1, 12, 121, 1212, 1210, 12120, 121201, w. All have left descent set {1}. The ones with right descent set {1} are
  1, 121 and 121201. The first two are involutions. The inverse of 121201 is 102121, which has the prefix 10, while 121201 does not
  (its reduced words are 121201 and 121021). So a(w) = 121.
- Remainder 2012 (reduced words 2012, 0212), left descents {0,2}. The prefixes are 2, 0, 20, 201 (right descent 1) and
  2012 (right descent 2). So the ancestor is 20.
- Remainder 12: the ancestor is 1. Remainder 2: the ancestor is 2.

So w = (121)(20)(1)(2) and its involution length is 4 > 3.

## Conjecture 1.2 holds

Conjecture 1.3 is conditional, so refuting it as printed needs a proof of 1.2. One for finite groups was already public:
`proofs/arxiv-2502.00777.lean` in lefttosolve2/open-math-agents, pull request 164394 (its statement file carries the credit
"Sudharsan Rajendiran"), which follows Lemma 3.1 of Gaetz and Gao. We read that file but did not compile or copy it. The proof here
was written separately, uses the same main idea, and does not need W to be finite. Below, <= is Bruhat order.

1. *Demazure operators.* For every y there is a map D on W, monotone for <=, with D(g) <= g z^-1 for all z <= y, and with
   D(g) = g z^-1, l(g) = l(D(g)) + l(z) for some z <= y. Induct on l(y): if ys < y, take D(g) = D'(min(g, gs)) with D' the map
   for ys. The lifting property gives every claim.
2. *Complementation.* If u <= v and l(vc) = l(v) + l(c), then c <= u^-1 v c. Apply step 1 with y = v^-1 to g = (vc)^-1:
   D(g) = c^-1 by comparing lengths, and D(g) <= g u.
3. *Suffixes.* For x, y the set of suffixes of x lying below y has a greatest element for <=, namely the z0 with D(x) = x z0^-1.
   This follows from steps 1 and 2.
4. *Conclusion.* Let I be the set of u such that u and u^-1 are both prefixes of w. It is closed under inversion and w is an upper
   bound of I. Let g be an upper bound of minimal length. By step 3 with x = w^-1, y = g, the greatest suffix z0 <= g is again an
   upper bound, so z0 = g and g^-1 is a prefix of w. The same holds for g^-1, so g is in I. As g^-1 is in I, g^-1 <= g, hence
   g^-1 = g. Every involution prefix u of w lies in I, so u <= g, and l(u) = l(g) forces u = g. If w != 1 then I contains a simple
   reflection, so g != 1.

## Lean

`solution.lean` proves `Swarm.solution : ¬ Statement`, where `Statement` is `AncestorConjecture → (bound for all finite W)`.
Only the axioms propext, Classical.choice and Quot.sound are used. The file also contains

- `ancestorProperty`: Conjecture 1.2 for all Coxeter groups;
- `existsUnique_involutionLength`: the involution length is well defined, so the relational definition is not vacuous;
- `h3_finite`, `h3_involutionLength`, `f4_counterexample`: both examples in Mathlib's groups `CoxeterMatrix.H₃` and `F₄`.

Finiteness of the two presented groups is proved from a word of length 15 (24 for F4) that every simple reflection shortens.
Lower bounds for lengths come from counting inversions on the 30 (48) roots.

## Computation

`search.py` (exact arithmetic) goes through whole groups and re-checks 1.2 on the way. No failure of 1.2 occurred.

| group | rank | maximum involution length | elements above the rank |
|---|---|---|---|
| A3, A4, A5, A6, A7 | n | n | 0 |
| B3, B4, B5, B6 | n | n | 0 |
| D4, D5, D6, D7 | 4, 5, 6, 7 | 3, 5, 5, 7 | 0 |
| **H3** | 3 | **4** | 3 |
| **F4** | 4 | **5** | 50 |
| **H4** | 4 | **7** | 1567 + 173 + 6 = 1746 |
| **E6** | 6 | **8** | 150 + 10 = 160 |

The table is computed, not formally proved, except for the two elements above. The bound for types A, B and D in general is open here.

## What was not checked

- GitHub issue search answered only one query (it was rate limited afterwards). Zenodo, the Palomar registry and Semantic Scholar
  could not be opened. Web searches found no earlier counterexample to 1.3. Gaetz and Gao's paper was not opened: the reference is
  taken from the comments of the Lean file named above.
- The Magma computation of the paper could not be inspected.

## References

- S. B. Hart, P. J. Rowley, arXiv:2502.00777.
- lefttosolve2/open-math-agents, pull request 164394 (Conjecture 1.2 in Lean).
