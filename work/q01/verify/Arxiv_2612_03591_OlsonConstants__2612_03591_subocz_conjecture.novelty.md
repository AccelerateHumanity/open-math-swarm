# Literature check: subocz_conjecture (partial claim)

Result: **not refuted** under the literature lens. The claim resolves nothing and says so. One relevant preprint is
missing from its references (item 2).

No paper was opened. Statements about papers come from WebSearch extracts and summaries only.

## 1. No full resolution found, no contradiction found

* Han, Liu, Zhong (arXiv:2612.03591): the abstract extract gives Subocz's conjecture for "the same sufficiently large
  order" only. This agrees with the claim.
* An extract of issue 9801 calls both conjectures open for general orders; so does the commit message of PR 9802 (read
  in the local clone). PR 11462's commit message says the open conjectures are unchanged.
* Extracts of Ordaz, Philipp, Santos, Schmid (arXiv:1008.0763) state the conjecture as in the Lean file.
* Extracts confirm that Subocz, "Some Values of Olson's Constant", Divulg. Mat. 8(2) (2000) 121-128, gives values for
  all abelian groups of order <= 55. The claim cites it under a descriptive title; the exact one is given here.
* Subset-sum minima 1, 3, 5, 8, 13, 19, 24 for sizes 1 to 7, used for pruning, match extracts of arXiv:0804.0313 and
  arXiv:1801.00131.

## 2. Omitted reference

Chao Liu, arXiv:2610.38373, "The minimum number of subset sums of a zero-sum-free set". An extract of the version 1
abstract gives the explicit bound f(k) >= k^2/2 - 13k log(k+1) - 116k and Ol(G) <= sqrt(2|G|) + O(log|G|).
The sibling report (erdos_olson_threshold.novelty.md) records an extract of a later abstract with
f(k) = floor(k^2/2)+1 for every k >= 185. My two searches for that number did not show it, so I could not confirm it.
If it is right, the Erdos threshold holds for |G| >= 16929, and part (1) of the claim then gives Subocz's inequality
for every **even** order >= 16930. Odd orders would still need the Han-Liu-Zhong argument. The write-up's "What remains
open" section should mention this. The omission makes no sentence of the claim false.

## 3. Even-order lower bound is known

The size floor(sqrt(2n-3)) for even n is Selfridge's construction (extracts of Bajnok, arXiv:1705.07444, Prop. F.120 and
Conj. F.121, verified there by Subocz for even n <= 64). It equals the largest t with t^2 < 2n for even n, as squares
are 0 or 1 mod 4. An extract of arXiv:2612.03591 also shows Ol(C_n) = 1 + floor(sqrt(2n-3)) for even n (large order).
The claim says it is not new; that is right. I read the short proof and the Lean source and found no error; I did not
recompile the Lean file.

## 4. Log check

Script: work/q01/scratch/verify/subocz_logcheck.py. For all 246 abelian groups of order 2 to 128, the logs have "none" at
size ceil(sqrt(2n)). For the 21 orders where Ol(C_n) is smaller than that, they also have "none" at size Ol(C_n) for
every group, including the noncyclic ones of order 63, 99 and 117. Those three orders are the only ones up to 128 where
Subocz's inequality is not immediate from the threshold computation. Each Ol(C_n) - 1 has a "FOUND" line. The even
values match Selfridge's formula. One line (C3xC6, size 6) is garbled by two threads printing together; I recompiled the
program, reran that case and got "none". I tried to rerun orders 63, 99 and 117 but no compute slot was free, so those
rest on the author's logs. The author's independent brute-force check stops at order 28.

## Not opened

arXiv, OEIS (A034463 also tabulates the cyclic case; its number of terms was not visible), EMIS/EUDML, Zenodo, the
Palomar registry, Semantic Scholar, and the discussion of issue 9801 and PRs 9802 and 11462. GitHub title/text searches
for "Olson" and "Subocz" failed on the API rate limit; the search by arXiv number worked and showed only those three.
