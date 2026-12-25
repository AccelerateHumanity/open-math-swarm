# The transpose of a non-trivial quad array is never a quad array

**Source.** A. Gordeev, L.-D. Öhman, *Resolvable Triple Arrays*, arXiv:2512.08681v2, Question 9.6 (published in Electronic J. Combin. 33(2), P2.35).
"Can the transpose of a quad array also be a quad array?"

**Verdict.** No, for non-trivial arrays, max(r,c) < v < rc, the paper's standing convention (Section 2.3).
For trivial parameters the answer is always yes (see the remark). The proof is complete and checked in Lean 4
(`solution.lean`, checker id `own_arXiv_2512_08681_Question_9_6_2ebd7f0f`).

## Definitions

An (r x c, v)-triple array has no symbol repeated in a row or column, every symbol occurs e times, and
|R_i ∩ C_j|, |R_i ∩ R_s| (i≠s), |C_j ∩ C_t| (j≠t) are constants (Definition 2.5). It is a quad array if
moreover |R_i ∩ R_s ∩ C_j| (i≠s) is a constant m (Definition 5.8).

## Theorem 1 (arithmetic form)

There are no integers r, c > e >= 2 with

    (r-1) | c(e-1),  (r-1) | e(e-1),  (c-1) | r(e-1),  (c-1) | e(e-1).

(The condition e | rc is not needed.)

**Lemma.** If 2 <= e < r, (r-1) | c(e-1) and (r-1) | e(e-1), then gcd(r,e) < gcd(c,e).

*Proof.* Put A = r-1, g = gcd(c,e), h = gcd(r,e). A divides gcd(c(e-1), e(e-1)) = (e-1)g, so
(e-1)g = kA with k >= 1. As A >= e, k <= (e-1)g/e < g. Modulo h we have e ≡ 0 and r ≡ 0, so e-1 ≡ -1 and
A ≡ -1; hence -g ≡ -k, i.e. h | g-k. Since g-k > 0, h <= g-k < g. ∎

*Proof of Theorem 1.* The lemma gives gcd(r,e) < gcd(c,e); with r and c exchanged it gives the
opposite strict inequality. ∎

## Theorem 2

If A is a quad array with max(r,c) < v < rc, its transpose is not a quad array.

*Proof.* Counting cells, ve = rc. From v < rc, e >= 2; from v > c, e < r; from v > r, e < c.
Each symbol lies in exactly e rows and e columns. If S ⊆ R_i, counting pairs (x, s) with x in S ∩ R_s and s ≠ i gives

    sum over s≠i of |S ∩ R_s| = |S|(e-1).      (*)

With S = R_i: (r-1)|R_i ∩ R_s| = c(e-1), so (r-1) | c(e-1).
Counting pairs (x, i) with x in C_j ∩ R_i gives r|R_i ∩ C_j| = re, so |R_i ∩ C_j| = e. With S = R_i ∩ C_j in (*):
(r-1)m = e(e-1), so (r-1) | e(e-1).
If the transpose is also a quad array, the same holds with r and c exchanged, contradicting Theorem 1. ∎

The argument uses only row-sets and column-sets, so it applies equally to the paper's unordered quad arrays
(the Lean statement is for arrays).

## Remark: trivial parameters

Every triple array with v = max(r,c) or v = rc is a quad array in both orientations.
If v = rc, distinct rows (columns) are disjoint and all triple intersections are empty.
If v = c, every row contains all symbols, so |R_i ∩ R_s ∩ C_j| = |C_j| = r and |C_j ∩ C_t ∩ R_i| = |C_j ∩ C_t|, a constant;
v = r is symmetric. So the non-triviality hypothesis is necessary, and the transpose of a quad array is a quad array
exactly when the parameters are trivial. (This remark is proved here by hand, not in Lean.)

## Checks

* `check.py 20000`: exhaustive over all r, c > e with r-1 and c-1 dividing e(e-1), 2 <= e <= 20000. It finds 387301 triples
  satisfying the lemma's hypotheses together with (c-1) | e(e-1); the lemma holds in all of them, and none is
  admissible in both orientations. The paper reports the same absence for e <= 10^5.
* `sanity.py`: the (4 x 9, 12) array of the paper's Figure 1 is a quad array and its transpose is a triple array but not a
  quad array (so Theorem 2 is not vacuous); a 3 x 7 Youden rectangle, a Latin square of order 5 and a 3 x 4 array of
  distinct symbols are quad arrays in both orientations.

## What remains uncertain

The mathematics is formally checked. Novelty is less certain: web searches, the later paper arXiv:2607.20275 (which cites the source;
text searched for quad arrays, none found) and a GitHub search by arXiv number showed no earlier answer. GitHub keyword searches
were partly rate limited. Zenodo, the Palomar registry and citation indexes could not be opened, and the journal
version was not compared with arXiv v2.

## References

* A. Gordeev, L.-D. Öhman, Resolvable Triple Arrays, arXiv:2512.08681.
* Triple arrays from ovals in finite projective planes, arXiv:2607.20275.
