# Correctness check: subocz_conjecture (partial claim)

Result: **not refuted**. Both parts hold; the target itself stays unresolved, as the claim says.

## Part 1: even order, Erdos threshold implies Subocz's inequality

* Checked by hand. The levels floor((i+1)/2), i < t, sum to floor(t^2/4) < m when t^2 < 4m. So the elements are
  distinct mod 2m, and a zero sum mod m forces the index set {0}, whose element is m, not 0 mod 2m. Given the
  threshold, a zero-sum free A in G has |A|^2 < 2|G| = 4m, so C_{2m} has a zero-sum free set of the same size.
* The definition uses `sInf`; zero-sum freeness passes to subsets and the defining set is nonempty, so
  Ol(G) = 1 + (largest zero-sum free size). The Lean hypothesis is the threshold for the one group G only.
* I recompiled `EvenOrder.lean` with `leancheck.py --probe`: exit 0, axioms propext, Classical.choice, Quot.sound.
  It is an implication and does not prove the target.
* The write-up's odd-order remark ({1,-2,3,...,t} works if n > t(t+1)/2 - 2, t >= 4) and part (c) are also correct.
* floor(sqrt(2n-3)) + 1 = ceil(sqrt(2n)) for even n, because 2n-2 and 2n-1 are 2 and 3 mod 4, never squares. So the
  match with Selfridge's formula is right.

## Part 2: orders 2 to 128

Recomputed with my own program (`work/q01/scratch/verify/subocz_corr/s.cpp`, driver `d.py`, comparison `cmp.py`, logs
`o_*.txt`). It shares no code with the claim's program and branches differently: elements of largest gain first, a gain
filter at each node, a stronger (superadditive) extension of the minima F, and an explicit invariance test for each
symmetry used. Groups are listed from primary decompositions.

* All 246 groups of order 2 to 128 were run to completion: no zero-sum free set of size ceil(sqrt(2|G|)).
* Ol(C_n) agrees with the claim's table for all 127 orders. Every zero-sum free set found was rechecked in Python.
* Orders with noncyclic groups where Ol(C_n) < ceil(sqrt(2n)): only 63, 99, 117. There the noncyclic groups were
  searched at size Ol(C_n) as well, and have no zero-sum free set of that size.
* A naive program with no pruning and no symmetry (`naive.py`) agrees with mine for all groups of order 2 to 24.

Shared dependency: like the claim, my search uses the lemma |S(A u B)| >= |S(A)| + |S(B)| and the published minima
1,3,5,8,13,19,24 for sizes 1 to 7. I did not re-prove the minima. Search extracts confirm 1,3,5,8,19,24;
the value 13 for size 5 is attributed there to Eggleton and Erdos (1972) without the number being quoted.

## Omission to correct in the write-up (not an error in the claim)

Chao Liu, arXiv:2610.38373, is not cited. Extracts of its abstract (mirror page) say the minimum number of nonempty
subset sums of a zero-sum free k-set is floor(k^2/2)+1 for every k >= 185. My deduction: if that preprint is right, the
threshold holds for |G| >= 16929, and by part 1 Subocz's inequality then holds for **every even order >= 16930**. With part
2, the even orders left are 130 to 16928. For odd orders this does not suffice. "What remains open" should say this.
The claim's sentence that Han-Liu-Zhong cover only sufficiently large orders agrees with the extracts.

## Not opened

arXiv, OEIS, Zenodo, the Palomar registry, Semantic Scholar, and the discussion of issue 9801 and PRs 9802 and 11462.
All literature statements above come from search extracts.
