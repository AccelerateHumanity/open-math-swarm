# Literature check: erdos_olson_threshold (partial claim, orders 2 to 128)

Result: **not refuted**. The claim holds as worded, but the write-up misses one directly relevant paper, and its
"What remains open" section should be corrected (item 1).

No paper was opened. Everything about papers below comes from WebSearch extracts and summaries only.

## 1. Missed paper: explicit bound for large sets

Chao Liu, arXiv:2610.38373, "The minimum number of subset sums of a zero-sum-free set" (v1 title: "A logarithmic
error term for subset sums of zero-sum-free sets"). The abstract, as shown in extracts of a mirror page
(globalresearchspace.com), says f(k) = floor(k^2/2)+1 for **every k >= 185**, where f(k) is the minimum number of
distinct nonempty subset sums of a zero-sum-free k-set in a finite abelian group. The v1 extract has only
f(k) >= k^2/2 - 13k log(k+1) - 116k. I did not see the proof and found no sign of peer review.

Consequence (my deduction, not a quoted statement): let k = ceil(sqrt(2n)) >= 185. A zero-sum-free k-set would have
at least floor(k^2/2)+1 >= n+1 nonzero sums in a group of order n, which is impossible. ceil(sqrt(2n)) >= 185 means
n >= 16929. So, if that preprint is right:

* the threshold statement holds for all |G| >= 16929;
* with the claimed computation, only 129 <= |G| <= 16928 is left, a finite range;
* the missing input is the bound for zero-sum-free sets of size 17 to 184.

The write-up says it could not tell whether the threshold is explicit and that an effective bound for |A| >= 17 is
needed. It should cite this paper. This is an omission; it does not make any sentence of the claim false.

## 2. No full resolution found

Several differently worded searches found no proof for all orders and no counterexample. Extracts of issue 9801 and
PRs 9802 and 11462 call both statements open for general orders. The commit messages of 9802 and 11462 (read in the
local clone) say the same. Han and Zhong (arXiv:2612.03591) is described as "sufficiently large order" only. The Lean
file names Han, Liu and Zhong as authors; several search extracts name only Han and Zhong. Check before citing.

## 3. No conflict with known results

* The minima 19 (size 6, Gao et al.) and 24 (size 7, Yuan and Zeng, any abelian group) are confirmed by extracts of
  arXiv:1801.00131 and arXiv:2612.03591.
* I compared all 127 computed Ol(C_n) with the classical formulas: floor(sqrt(2n-3)) for even n, and the
  {1,...,t} and {1,-2,3,...,t} sizes for odd n. They differ only at n = 25 and n = 75, each one larger.
  Both are known: extracts of OEIS A034463 give a(25) >= 7 and a(75) >= 12, and arXiv:1705.07444 names n = 25 as an
  exception found by Subocz. I rechecked both printed witnesses; they are zero-sum free.
* A034463 (a(n)+1 is the Olson constant of C_n) is prior data for the cyclic case and should be cited. I could not see
  how many terms it lists, so part of the cyclic computation may already be known.
* Subocz (2000) already covers all abelian groups of order <= 55.

## 4. Log check

The logs contain a "none" line for all 246 groups of order 2 to 128 at size ceil(sqrt(2n)). For C3xC6 two threads
printed on the same line, so a line parser misses it; I reran that case and got "none". I did not rerun the large cases.
I read the search program and found no error, but correctness of the search was not my lens.

## Not opened

arXiv, OEIS, Zenodo, the Palomar registry, erdosproblems.com, and the full discussion of issue 9801 and PRs 9802 and
11462 (extracts only). GitHub API searches failed because of the rate limit.

Script: work/q01/scratch/verify/olson_formula.py (run it from the claim's scratch directory).
