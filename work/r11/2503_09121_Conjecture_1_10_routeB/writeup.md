# Conjecture 1.10 of arXiv:2503.09121 is false (Delta = 3 counterexample)

**Source.** M. Ouyang, *On restricted sumsets with bounded degree relations*, arXiv:2503.09121 (v3), Conjecture 1.10.

**Statement (as in the paper).** Let Delta >= 1 be an integer, let A, B be finite (nonempty) subsets of Z with |B| <= |A|,
and let R ⊆ A x B have maximum degree at most Delta on B: for each b in B, at most Delta elements a in A have (a,b) in R.
Then |A +_R B| >= |A| + |B| - 1 - floor(5 Delta/2), where A +_R B = {a+b : a in A, b in B, (a,b) not in R}.

Known results: Theorem 1.5(i) gives |A +_R B| >= |A|+|B|-3 Delta, which is the same bound as the conjecture for Delta = 1, 2.
Theorem 1.9 constructs examples with |A +_R B| = |A|+|B|-1-floor(5 Delta/2).

**Verdict: disproved.** The conjecture already fails at Delta = 3, the first open case.

## Counterexample (Delta = 3)

- A = [0,19] \ {1, 8, 9, 18} = {0,2,3,4,5,6,7,10,11,12,13,14,15,16,17,19}, so |A| = 16.
- B = [0,15], so |B| = 16.
- S = {0,1,2,3} ∪ {8,9} ∪ {23,24} ∪ {31,32,33,34}, the 12 deleted sums. Here {23,24} = {8,9} + 15.
- R = {(a,b) in A x B : a+b in S}.

A + B = [0,34] has 35 elements. Since R contains every pair whose sum is in S, A +_R B = (A+B) \ S, which has 35 - 12 = 23 elements.
The degree of b in R is |(A+b) ∩ S|. For b = 0..15 these degrees are 3,3,3,3,3,3,3,3,3,3,2,2,3,3,3,3, so all are at most 3.
For example, for b = 0 the intersection is A ∩ S = {0,2,3}. For b = 1 it is {1,3,14}. For b = 2 it is {2,8,9}. For b = 15 it is {15,17,18}.

So |A +_R B| = 23 < 24 = 16 + 16 - 1 - floor(15/2). The bound of Theorem 1.5(i), 16 + 16 - 9 = 23, is attained, so that
theorem is sharp at Delta = 3.

**How it beats the paper's construction.** In Theorem 1.9, A is an interval with one gap. Here A has four holes: one next to each
end (1 and 18) and a gap {8,9} of length 2 in the middle. Each hole adds one element to A+B beyond |A|+|B|-1, giving 35 = 31 + 4.
The holes next to the ends let a block of Delta+1 = 4 sums be deleted at each end of A+B while every translate still meets that block
in at most 3 elements. The middle gap is deleted twice, as {8,9} and {8,9}+15. Because A is longer than B, no translate A+b contains
both copies in full. The paper (end of Section 4) needs exactly that to fail when 2r > Delta. Net loss: 12 - 4 + 1 = 9 = 3 Delta.

## Further counterexamples (found by simulated annealing, checked from the definition)

Each one has |A| = |B|, A ⊆ [0, L] and B an interval, and is listed in `verify.py`:

| Delta | abs. A = abs. B | abs. A+_R B | conjectured bound | abs. A + abs. B - 3 Delta |
|---|---|---|---|---|
| 3 | 16 | 23 | 24 | 23 |
| 5 | 27 | 40 | 41 | 39 |
| 6 | 28 | 39 | 40 | 38 |
| 7 | 31 | 43 | 44 | 41 |
| 8 | 39 | 56 | 57 | 54 |

For Delta = 4, about 200 annealing restarts (N = 36, 280 s) found nothing below the conjectured value |A|+|B|-11.
We therefore do not claim a counterexample for every Delta >= 3, and we have no general family. The correct constant is open:
it lies between floor(5 Delta/2)+1 and 3 Delta, and it equals 3 Delta at Delta = 3.

## Verification

- `verify.py` (plain Python) rebuilds R from S for all five examples. It checks that |B| <= |A|, that the maximum degree on B is
  at most Delta, and that |A +_R B| is below the conjectured bound.
- `solution.lean`: a Lean 4 / Mathlib formalization. `Statement` is the conjecture, with A, B as `Finset ℤ`, R as a finite set of
  pairs with R ⊆ A ×ˢ B, the degree on B bounded by Delta, and floor(5 Delta/2) taken in ℚ. Nonemptiness of A and B is added as a
  hypothesis; this only weakens the statement, so it makes the disproof stronger. `theorem solution : ¬ Statement` instantiates
  the Delta = 3 example and checks it by `decide +kernel` (kernel reduction, not native_decide).
  **Accepted by the checker: PASS, id own_arXiv_2503_09121_Conjecture_1_10_88c5a810** (axioms: propext, Classical.choice, Quot.sound).
- `sa.cpp`: the annealing search used to find the examples. It is not needed to check the result.

## Prior-art check
cloud/prior.py: no tracker or GitHub hits. The GitHub issue search hit an API rate limit. Zenodo, the Palomar registry and Semantic
Scholar are blocked on this machine and were NOT searched. Two web searches found no follow-up work and no counterexample. Only search
extracts were seen; the arXiv source was read from the local bulk copy.

## Uncertainty
The Delta = 3 counterexample is fully checked, in Python and in Lean. The questions of which Delta >= 4 fail (Delta = 4 is undecided)
and what the true extremal constant is are open.
