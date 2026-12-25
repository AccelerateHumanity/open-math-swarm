# An infinite antichain of first-order definable conjugacies (arXiv:2301.04252, Problem 7.16)

**Source.** J. Araújo et al., *Conjugacy in Abstract Semigroups, Transformation and Diagram Monoids, and Conjugacy Growth*, arXiv:2301.04252v3, Problem 7.16: "Is it possible to find an infinite set of first-order definable notions of conjugacy for semigroups such that these notions form an infinite anti-chain?"

**Definition (Section 1.1 of the paper).** A conjugacy notion is an equivalence relation defined in the language of the class that coincides with group conjugacy when the algebra is a group. Notions are ordered by inclusion: r is contained in s if this holds in every semigroup.

**Verdict.** Yes. Proved below; statement and proof accepted by the Lean checker (`solution.lean`).

**Known before.** T. Jack (arXiv:2411.16284, Section 7) constructed an infinite chain and calls this a partial answer to the earlier chain/antichain question.

## Construction

Natural conjugacy (1.8): a ~n b iff there are g, h in S^1 with ag = gb, bh = ha, hag = b, gbh = a. It is an equivalence relation. If g or h is 1 then a = b, so ~n is defined by the first-order formula "a = b, or such g, h exist in S".

For k >= 2 let C_k(a) be the condition a^k = a^(k+1) and a^(k-1) != a^k. Define

> a ~_k b iff a ~n b, or C_k(a), C_k(b) and a^k ~n b^k.

**Theorem.** The relations ~_k (k >= 2) are first-order definable notions of conjugacy, and ~_m is contained in ~_k only if m = k.

*Proof.*

1. *Powers.* If g, h witness a ~n b, they witness a^i ~n b^i for i >= 1. Indeed a^i g = g b^i and b^i h = h a^i by induction. For i >= 2, h a^i g = (h a^(i-1))(a g) = b^(i-1) h a g = b^i, and dually g b^i h = a^i. In particular b^i = h a^i g, so a^i = a^j implies b^i = b^j. By symmetry C_k(a) holds iff C_k(b) holds.
2. *Equivalence.* Reflexivity and symmetry are clear. For transitivity, let a ~_k b ~_k c. If both steps are ~n, use transitivity of ~n. Otherwise one step uses the second clause, so C_k holds for two of the elements including b, and by step 1 for all three. Both steps give ~n between k-th powers (by step 1 for a ~n step), so a^k ~n c^k.
3. *Groups.* In a group, a^k = a^(k+1) gives a = 1, and then a^(k-1) = a^k. So C_k never holds and ~_k = ~n, which is group conjugacy: ag = gb gives one direction, and h = g^(-1) the other.
4. *Definability.* For fixed k, all conditions are first-order in the language of one binary operation, with no parameters.
5. *Incomparability.* Let S be the multiplicative semigroup of Z/3^m, m >= 2, and a = 3, b = -3. Then a^m = b^m = 0, while a^(m-1) and b^(m-1) are not 0. So C_m(a) and C_m(b) hold and a ~_m b. Let k != m.
   - C_k(a) fails. If k < m, a^k = a^(k+1) would give a^k = a^m = 0. If k > m, a^(k-1) = a^k = 0.
   - a ~n b fails. In a commutative semigroup ~n is equality: a = gbh = (ag)h = hag = b. But 3 != -3 modulo 3^m, since 3^m does not divide 6.

   So a ~_k b fails, and ~_m is not contained in ~_k. QED

## Two remarks (proved here, not in the Lean file)

**The antichain lies between ~n and trace conjugacy.** In every epigroup, ~n is contained in ~_k and ~_k in ~tr. The paper has ~n contained in ~tr (stated in the proof of Theorem 2.26). If the second clause holds, put e = a^k and f = b^k; these are idempotents with a^ω = a^(ω+1) = e and b^ω = b^(ω+1) = f. Take g, h with eg = gf, fh = he, heg = f, gfh = e, and put g' = eg, h' = he = fh. Then g'h' = (egh)e = (gfh)e = e, h'g' = heg = f, g'h'g' = eg' = g', h'g'h' = fh' = h' and h'eg' = heg = f. These are the conditions (1.10) for a ~tr b.

**Finite sets of indices.** For a finite set X of integers >= 2, let ~_X be the union of ~n and the ~_k with k in X. The conditions C_k exclude each other, so the same proof shows that ~_X is a first-order definable conjugacy. By step 5, ~_X is contained in ~_Y iff X is a subset of Y. So the finite subsets of an infinite set, ordered by inclusion, embed in the order of definable conjugacies. This gives infinite chains, infinite antichains and every finite poset.

## Lean statement

`Statement` asks for an infinite set F of rules assigning a binary relation to each semigroup in `Type u` such that each member is an equivalence relation on every semigroup, equals `IsConj` on every group, and is defined in all semigroups by one parameter-free formula with two free variables (Mathlib's `FirstOrder.Language`, one binary function symbol), and such that F is an antichain for inclusion. The proof holds for every universe u. Mathlib semigroups may be empty, which changes nothing. `natConj_iff_withOne` checks the form of ~n used against (1.8). The paper takes S^1 = S if S is a monoid; mapping the adjoined 1 to the identity shows that this gives the same relation.

Checker id: `own_arXiv_2301_04252_Problem_7_16_7fe83220`. `check.py` also tests the equivalence property for k = 2, 3, 4 on all 122 semigroup tables of order at most 3, and the witnesses in Z/9 and Z/27.

## What remains uncertain

- **Interest.** The family is elementary and somewhat artificial: it modifies ~n only on elements of index k and period one. The problem as printed asks for nothing more. Whether there is an infinite antichain of notions that are useful in their own right is a different, informal question.
- **Novelty.** Web searches and the text of arXiv:2411.16284 showed no earlier answer. GitHub search was partly rate limited. Zenodo, the Palomar registry, Semantic Scholar's citation lists and the journal version could not be opened.

## References

- arXiv:2301.04252v3, Sections 1.1 and 1.2, Theorem 2.26, Problem 7.16.
- T. Jack, *Answering Five Open Problems Involving Semigroup Conjugacy*, arXiv:2411.16284, Section 7.
