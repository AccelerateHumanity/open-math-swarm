# Referee report (correctness): curling number conjecture, partial result

Verdict: **not refuted**. The conjecture stays open. The partial theorem and both corollaries hold, given Corollary 6 of arXiv:math/0602498.

## Formal statement
`k` is the sSup of a nonempty bounded set, so it is the usual curling number. `S` appends `k`, and `h` excludes the empty list.
The statement is faithful and has no edge case that makes it trivial.

## Steps checked by hand
- Lemma 1(i): a new tail letter forces the next curling number to be 1. (ii): [e-(k-1)p, e-1] lies in [e-kp+1, e] since p >= 1, and e-1 >= n. OK.
- Lemma 2: the power is not a suffix of u, so it covers e. If p <= i then x[e+p] = x[e] < a, impossible. If p >= i+1 then
  e-(k-1)p >= e+i-kp+1, so x[e] >= k-1 >= a, impossible. The case i = 0 is included. OK.
- Lemma 3: if e is the last position before the run with value <= a, then e >= E >= n+1, and Lemma 2 at level a+1 gives a value > M. OK.
- Theorem, c = a: r(f) >= s holds for large m by induction; the shifted a-th power has length <= p < ap and ends at m. OK.
- Theorem, c >= a+1: (c-1)q' >= cq from q' >= 2q and c >= 2. All indices stay inside the two powers, since q >= R. The interval has length
  cq+R, giving R+1 consecutive ends of c-th powers, all >= max(n, E). This contradicts Lemma 3. OK.
- Corollary 1 and Corollary 2 follow. a < b holds because a constant tail has unbounded curling numbers.

## Sources
- arXiv:math/0602498, text read: definition (10) and Corollary 6 ("contains every integer >= m") say what is claimed. Its proof was not re-derived.
- Hughes, `Challenge.lean` read: `recurrent_222322232` is for all nonempty integer seeds, so a = 2 follows from it. Lean not run.
- Mukhi, README and PDF read up to the start of the proof of Theorem 10: seeds over {2,3} only, as claimed. Lean not run.
- Not opened: Zenodo, Palomar, OEIS, MathWorld. Novelty was not assessed under this lens.

## Independent computation (`scratch/verify/curling_ref.py`, own code)
- First 4 in A^(2) at 42, first 5 in A^(3) at 343, first 6 in A^(4) at 3908.
- 60000 random orbits up to their first 1 (66110 tail terms, 11858 excursions at levels 2 to 7): Lemmas 1 and 2 hold.
- The shift step of case c = a, tested as an implication on 13432 instances: no violation.
- The overlap step of case c >= a+1, tested symbolically (union-find on the forced equalities) for c = 2..5, q <= 12, all R <= q
  and q' from 2q to 3q+5 (4472 parameter sets): the claimed period-q interval is always forced.
- Two early runs stopped on mistakes in the test script, not in the proof: the letter just before a first 1 may be new, which
  Lemma 1(i) allows since it assumes no 1 ever comes; and a seed generator was too short. Both were corrected.

## Remarks (not flaws)
The result is vacuous if the conjecture is true, is not effective, and does not settle the Lean target. The write-up says so.
