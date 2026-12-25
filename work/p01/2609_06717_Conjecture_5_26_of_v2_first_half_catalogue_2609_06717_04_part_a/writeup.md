# Three entries meet all but at most γ inversions of an indecomposable 1324-avoider

**Source.** L. Meng, *Residual structure and growing inversion-monotonicity regions for 1324-avoiding permutations*, arXiv:2609.06717v2, Conjecture 5.26, first half. The paper proves the case γ = 0 (Theorem 5.27) and the second half (γ + 2 entries meet all inversions, Theorem 5.29). It says the first half "remains open" and was verified for length at most 12 with γ ≤ 6 (its appendix on computations says length at most 14).

**Statement.** Let τ be an indecomposable 1324-avoiding permutation of length m with inv(τ) = m − 1 + γ. Then three entries of τ meet all but at most γ of its inversions. (For m < 3 there are no three entries; take all m.)

**Verdict.** True. Complete proof below, formalized in Lean 4 (`solution.lean`, accepted by the project's checker with id `own_arXiv_2609_06717_Conjecture_5_26_first_1d02d1a7`, axioms propext, Classical.choice, Quot.sound). Together with Theorem 5.29 of the paper this settles Conjecture 5.26, and it makes Proposition 5.31 of the paper unconditional.

## Proof

Regard entries as points (i, τ(i)). Two entries are *comparable* if one is to the lower left (SW) of the other; otherwise they form an inversion. Let G be the inversion graph. For m ≤ 2 take all entries, so let m ≥ 3. G is connected because τ is indecomposable, so every entry lies in an inversion.

An entry is *dominated* by a set D if it lies in D or forms an inversion with an element of D.

**Step 1 (types of inversions).** Let {x, y} be an inversion and z an entry it does not dominate. Then z is comparable to both x and y. It cannot be SW of one and NE of the other, since x and y would then be comparable. So z is SW of both or NE of both. Call {x, y} *low* if some entry is SW of both, and *high* if some entry is NE of both. An inversion that is both low and high gives a 1324, with x and y as the "32". Hence no inversion is both, and an inversion that is neither low nor high dominates every entry.

**Step 2 (a low and a high inversion sharing an entry).** Let {x, y} be low and {y, w} high. Then x ≠ w, and {x, y, w} dominates every entry. Indeed, let z be undominated. By Step 1 applied to {x, y}, z is SW of x and y, as {x, y} is not high. By Step 1 applied to {y, w}, z is NE of y and w, as {y, w} is not low. So z is both SW and NE of y, a contradiction.

**Step 3 (one of the two cases occurs).** Suppose every inversion is low or high, and no low inversion shares an entry with a high one. Since G is connected, either all inversions are low or all are high. An inversion containing the entry of value 1 is not low, and an inversion containing the entry of value m is not high. Both of these entries lie in inversions, a contradiction.

So there is a set D that dominates all entries and is either an inversion {x, y}, or {x, y, w} with {x, y} and {y, w} inversions. That is, *G has a connected dominating set of size 2 or 3*.

**Step 4 (counting).** At least |D| − 1 inversions lie inside D. Each of the m − |D| entries outside D forms an inversion with an element of D, and these inversions are distinct because each has exactly one endpoint outside D. So D meets at least (|D| − 1) + (m − |D|) = m − 1 inversions and misses at most γ. If |D| = 2, add any third entry. ∎

## Checks

`check.py` runs through all indecomposable 1324-avoiders of length 2 to 9 and asserts Steps 1 to 4 on each one, with no failure. Results:

| m | avoiders | with a dominating inversion | triple used | no two entries leave ≤ γ inversions |
|---|---|---|---|---|
| 5 | 69 | 67 | 2 | 0 |
| 6 | 396 | 378 | 18 | 0 |
| 7 | 2355 | 2243 | 112 | 8 |
| 8 | 14363 | 13765 | 598 | 44 |
| 9 | 89706 | 86762 | 2944 | 146 |

The last column shows that "three" cannot be replaced by "two" for m = 7, 8, 9.

The Lean statement indexes entries by position and asks for a set T with exactly min(3, m) elements. Indecomposability means that no proper nonempty initial segment of positions is mapped into the initial segment of values of the same length.

## Prior art and what was not searched

No earlier solution was found by web searches or by a GitHub search for the arXiv number and several phrasings. All eight files on the main branch of open-math-agents named after this paper were scanned (docstrings, theorem names and keywords, not read in full); they concern the counting and monotonicity problem, not this statement. Its unmerged pull requests were not opened. Zenodo, Semantic Scholar and the Palomar registry could not be reached. Version 2 of the paper is the version read.

## Correction (December 25, 2026): not first

Noted on 28 November 2026 in KrispWaffle/solved-math: it follows from G. Bacsó, Zs. Tuza, M. Voigt, 'Characterization of graphs dominated by induced paths', Discrete Math. 307 (2007), 822-826, https://doi.org/10.1016/j.disc.2005.11.035 , and lemmas of the source paper: https://github.com/KrispWaffle/solved-math/blob/main/results/residual-base-inequality/AUDIT.md

Our work was found independently and is checked in Lean, but it is not the first.

## References

- L. Meng, arXiv:2609.06717v2.
