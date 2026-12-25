# Conjecture 7.4 of "Coincidences and Growth of Boxed Mesh Patterns" (arXiv:2609.13764v1)

**Verdict: partial.** The conjecture is neither proved nor refuted here. Proved: closure properties
of the set of solvable permutations, and an infinite explicit solvable family. Computed: exhaustive
verification beyond the paper's m <= 8 (Section 3).

## 1. Statement

A sequence w contains Box(2143) if there are positions i1<i2<i3<i4 with letters
b=w(i1), a=w(i2), d=w(i3), c=w(i4), a<b<c<d, such that no other entry lies in the *box*: position
strictly between i1 and i4 and value strictly between a and d.

For pi in S_m, rho in S_{m-1}: J_rho(pi) = (2pi_1-1, 2rho_1, 2pi_2-1, ..., 2rho_{m-1}, 2pi_m-1).

> Conjecture 7.4. Let m >= 1. For every pi in S_m there is rho in S_{m-1} such that J_rho(pi) avoids Box(2143).

Call pi *solvable* if such a rho exists, and J_rho(pi) then a *solution* of pi. The solutions are
exactly the permutations of odd length with odd values at odd positions (and so even values at even
positions) that avoid Box(2143); pi is read off the odd positions.

## 2. What is proved

**Symmetry.** Inverse and reverse-complement map alternating permutations of odd length to
alternating ones and fix Box(2143). So pi solvable implies pi^{-1} and rc(pi) solvable.

**Theorem 1 (sums).** If pi1, pi2 are solvable, so are the direct sum and the skew sum of pi1 and pi2.

*Proof.* Let s1, s2 be solutions, of lengths 2m1-1, 2m2-1. Direct sum: take s = s1, 2m1, s2+2m1.
It is alternating with the right odd entries. The middle entry e=2m1 is in no inversion, while each
letter of 2143 is in one, so e is not a letter of an occurrence. If b is in s1 and c in s2, then e
is in the box, a contradiction. If c is in s1, all letters are in s1; if b is in s2, all are in s2.
Both contradict avoidance.
Skew sum: take s = s1+2m2, 2m2, s2. Everything before e=2m2 is larger, everything after it smaller.
Since b<c with b before c, the pair (b,c) does not involve e and lies inside one of the two parts;
then all four letters, being positioned between b and c, lie in that part. Contradiction. QED

Hence all separable permutations are solvable.

**Theorem 2 (inflation).** Let pi be solvable, and let theta be 12 or 1(+)tau(+)1 with tau solvable.
Then the permutation obtained from pi by inflating any one entry by theta is solvable.

*Proof.* theta has a solution B that starts with its minimum and ends with its maximum: B=123 for
theta=12, and the solution from Theorem 1 otherwise. Let s be a solution of pi and s* the
inflation of the corresponding odd entry x of s by B. |B| is odd, so s* is alternating, and its odd
entries form the inflated permutation. Suppose (b,a,d,c) is a boxed occurrence in s*. B occupies an
interval of positions and an interval of values.
- No letter in B: the occurrence projects to s. B is not in the box, so x is not either: a boxed
  occurrence in s. Exactly one letter in B: replacing it by x gives a boxed occurrence in s.
- b,c both in B: a,d are between them in position, so all four are in B. a,d both in B: b,c are
  between them in value, so all four are in B. Either way B contains Box(2143), a contradiction.
- Otherwise exactly two letters are in B. {b,d}: a is between them in position, so a is in B, a
  contradiction. {a,c}: likewise with d.
- {b,a} in B, d,c not. Let M = max B, the last entry of B. M is neither a (a<b) nor b (a comes
  after b). So M is positioned after a and before c, and b<M<d. M is a non-letter in the box.
- {d,c} in B, b,a not. Let N = min B, the first entry of B. N is neither d (c<d) nor c (d comes
  before c). So N is positioned after b and before d, and a<N<c. N is a non-letter in the box. QED

**Theorem 3.** If pi in S_m avoids Box(2143), then pi(+)1 and 1(+)pi in S_{m+1} are solvable, with
rho = pi in both cases.

*Proof.* J_pi(pi(+)1) = (2pi_1-1)(2pi_1)...(2pi_m-1)(2pi_m)(2m+1), the doubling Delta(pi) of the
paper followed by a new maximum. J_pi(1(+)pi) is 1 followed by Delta(pi)+1. By Proposition 7.6 of
the paper, Delta(pi) avoids Box(2143). A final global maximum could only be the letter c, which
needs a larger letter; an initial global minimum could only be b, which needs a smaller one. Neither
is in an occurrence. QED

So S_{m+1} contains at least |Av_m(Box(2143))| solvable permutations. This is superexponential if
Conjecture 7.5 holds; a Lean proof of 7.5 is reported in lefttosolve2/open-math-agents
(proofs/arxiv-2609.13764.lean), which we did not re-check.

**Consequence.** A counterexample of minimum length is neither a direct sum nor a skew sum of
shorter permutations, and has no two adjacent entries v, v+1 in this order.

## 3. Computation

- `exist.cpp`: every pi in S_m has a rho for all m <= 11 (39,916,800 permutations at m = 11), by plain
  exhaustive search without the reductions above; each rho found is re-checked by a second routine.
- `verify_lemmas.py`: tests Theorems 1-3 and the symmetries against the literal four-point
  definition of Box(2143) on all small cases. No failure.
- `cnt.cpp`: the minimum over pi in S_m of the number of admissible rho is 10, 23, 40, 100 for
  m = 6, 7, 8, 9 (from `stats.py`: 1, 1, 2, 5 for m = 2..5). The first minimisers printed are direct
  sums of blocks 21 and 1, such as 21436587 (except at m <= 5).
- `sat.py`: a rho exists for bit-reversal, two irrational-rotation (golden ratio, sqrt 2)
  permutations, their reverses, and one random pi, at m = 8, 16, 24, 32, 40.

These are computer checks, not proofs in Lean.

## 4. Routes that fail (exact small data)

- Filling the gaps online, knowing only the entries of pi read so far, loses at m=6 (`game.cpp`).
  Knowing one further entry loses at m=8 (`look.cpp`).
- Keeping earlier evens fixed when a new last entry is appended leaves some pi unsolved from m=5,
  for example 42153 (`her.cpp`).
- Requiring each even value to lie between its neighbouring odd entries, or each even position
  between the positions of its neighbouring odd values, fails at m=4 (`cls.cpp`). The first of these
  was already recorded in issue 8478 of the-omega-institute/trureturing.
- "Some entry of pi can be deleted so that every solution of the rest extends at a corner" fails for
  21354, and for indecomposable pi first at 241635 (`ins.cpp`, `ins2.cpp`).
- Minimising a potential. Box(12) occurrences are the cover relations of the dominance order on the
  points. For every pi with m <= 7, all rho minimising the sum over covers of (position
  difference)*(value difference) avoid Box(2143) (`pot.cpp`). In annealing runs with m = 8, 12, 18
  (25 random pi each) the best rho found always avoided it (`ann.cpp`). We have no proof, and a
  one-swap argument cannot give one: some non-avoiding rho are local minima under swaps of two even
  values, from m=6 on (`pot.cpp`, `desc.cpp`). Many potentials were tried, so agreement on small
  cases is weak evidence.

## 5. What remains open

The conjecture for general pi: by Section 2 it suffices to treat pi that are sum- and
skew-indecomposable and have no adjacent v, v+1. The most concrete lead is whether minimisers of the
area potential always avoid Box(2143). `draft.lean` contains the statement only; it compiles.

## 6. Prior art and sources

- arXiv:2609.13764v1, the abstract and the part of Section 7 from Proposition 7.3 on were read.
- the-omega-institute/trureturing issues 8478 (open, on this conjecture), 8661 (closed as its
  duplicate), 20341 (Conjecture 7.5): issue texts read; the five comments on 8478 were not read.
- Web searches found no resolution. Zenodo, Semantic Scholar and the Palomar registry could not be
  opened, and part of the GitHub lookup hit rate limits.
- Theorems 1-3 are short, and we do not know whether they are recorded elsewhere.
