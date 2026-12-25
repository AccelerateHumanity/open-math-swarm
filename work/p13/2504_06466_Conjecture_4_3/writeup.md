# arXiv:2504.06466, Conjecture 4.3: already solved (after correcting an index shift)

**Source.** Barrese, Elder, Harris, Simpson, *Enumerating Flat Fubini Rankings*, arXiv:2504.06466v1, Conjecture 4.3.

**Printed statement.** With s_n the number of flattened Fubini rankings of length n (strict runs, strictly increasing run leaders),
sum_{n>=0} s_n x^n = sum_{n>=0} 2^{-(n+1)} prod_{i=1}^n (1 + x(1+x)^i).

**The printed indexing is false.** The coefficient of x^2 on the right is sum_n n^2/2^{n+1} = 3, but s_2 = 1 (only 12). The paper's own Table 2 also gives s_2 = 1, s_3 = 3.
The intended statement is

  (*) sum_{n>=0} s_{n+1} x^n = sum_{n>=0} 2^{-(n+1)} prod_{i=1}^n (1 + x(1+x)^i).

## Verdict: already solved

(*) is proved, with the same remark on the index, in *Run polynomials of strictly flattened Fubini rankings*, GitHub account xieboyan1, 26 November 2026
(https://github.com/xieboyan1/strictly-flattened-fubini-rankings, commit 3ea72b8, `paper/strictly-flattened-rankings.tex`, Theorem "main" and the display after it, u = t = 1). We read that lemma and theorem; the argument is correct and refines (*) by runs and distinct ranks.
The refined finite formula is also the target of a Lean proof merged 18 December 2026 (https://github.com/lean4human/L4H-20261211-024954-4B9C-StrictlyFlattenedFubiniRunDistribution, PR 2). We read its target but did not compile it.

The proof below was found independently, before we located that work, and uses essentially the same factorization. **No priority is claimed.** What we add is a Lean check of (*) itself as a convergent series, and of the failure of the printed indexing (`solution.lean`).

## Proof of (*)

Call a word u *good* if every letter other than the first is larger than its predecessor or smaller than everything after it.

1. *Flattened means: the first letter is smaller than all others, and the rest is good.* If w is flattened, a run leader is smaller than every later letter: those in its run, and those in later runs, whose leaders are larger. So w_1 < all others, and in the tail every letter not exceeding its predecessor is a leader. Conversely, under the condition every leader is smaller than all later letters, in particular than later leaders. (The first letter of the tail exceeds w_1, so it is not a leader.)
2. *Delete the first letter.* In a flattened Fubini ranking of length m+1 the first entry is the only 1. Deleting it and subtracting 1 gives a bijection onto good Fubini rankings of length m. So s_{m+1} = |R_m|, R_m the good Fubini rankings of length m.
3. *Good words on n letters.* Let H_n(x) count good words over an n-letter ordered alphabet by length. Then H_n = prod_{i=1}^n (1 + x(1+x)^i). Let a be the least letter. Words without a contribute H_{n-1}. Otherwise split at the last a: w = p a v'. Any a that is not the first letter must be smaller than everything after it, so an a in p can only be the first letter of w. No other letter b > a of p is smaller than everything after it, so each, unless first, exceeds its predecessor. Hence p is an optional a followed by a strictly increasing word on the other n-1 letters (a subset), and v' is a good word on those letters. Conversely all such choices give good words. The factor is (1+x)(1+x)^{n-1}x, so H_n = H_{n-1}(1 + x(1+x)^n).
4. *Standardise.* Replacing each letter by 1 + the number of smaller entries preserves goodness and gives a Fubini ranking. A ranking r with k distinct values comes from C(n,k) words over [n]. So [x^m]H_n = sum_{r in R_m} C(n, k(r)).
5. *Sum.* sum_{n>=0} C(n,k) 2^{-(n+1)} = 1 for every k. Hence sum_n 2^{-(n+1)} [x^m]H_n = |R_m| = s_{m+1}. QED

## Checks

`check.py`: brute force from the definition gives s_0..s_7 = 1,1,1,3,9,35,157,799; the series coefficients 0..9 are 1,1,3,9,35,157,799,4525,28131,189961; step 3 verified for n<=4, m<=6; step 2 for m<=6.

`solution.lean` (id own_arXiv_2504_06466_Conjecture_4_3_index_0618e907, accepted by our checker; standard axioms only): `Statement` is (*), coefficient by coefficient as a convergent real series; `printed_false` refutes the printed indexing.

## Not checked

OEIS A338793, Zenodo, the Palomar registry, Semantic Scholar and the journal version (doi:10.26493/2590-9770.1883.9e1) could not be opened or were not read. The journal version may have corrected the index.
