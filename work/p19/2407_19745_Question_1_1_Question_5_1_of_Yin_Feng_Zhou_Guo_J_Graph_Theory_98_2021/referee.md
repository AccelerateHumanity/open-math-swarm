# Referee report: Aut A(n,k,r)

**Result: no flaw found (refuted = false).** The proof is conditional on the quoted published theorems and on computation where the write-up says so.

## Statement
Question 1.1 of arXiv:2407.19745v1 was read in full and agrees with the write-up. The paper's Theorem 1.2 covers r = k, and r = 2 < k = n. The write-up agrees with it.
For (4,3,2) only the order (1728) is given. The question says "determine the group", so this one graph on 24 vertices is answered by order only. The claim says so openly. n = 2 is K_2.

## Steps re-derived by hand
- (1.1)-(1.5), the Vandermonde identity (2.1) and the bound E_a <= N_a Q_a are correct.
- Section 2: checked the cases a = 0, r = k, d = 2, r = 2, a = 1 (d <= r and d = r+1, all sub-cases of eps and m), a = 2, the step a -> a+1, and the conclusion. Correct.
- Section 4: checked a = 0, a = 1 (both ranges of d, with the numerical inequality for 13 <= r < 400; for r >= 17 the argument in the text is enough), a = 2 and the step to larger a. Correct.
- Lemma 3.2 is correct. The odd part of F is non-empty, contains no transposition, and the stabiliser {h : F'h = F'} is normal.
- Ganesan Theorem 1.1 and Huang-Huang Theorem 3.9 were read in the arXiv texts and say what is used. |Aut Cay(A_n, 3-cycles)| = (n!)^2 was confirmed by nauty for n = 5, 6 (82944 for n = 4).

## The quoted theorem (Y)
The original paper of Yin et al. could not be opened. Its use is not a risk, because Aut A(n,k,1) = S_n x S_k (2 <= k < n) has a short proof:
- m = n-k >= 2. The neighbours of x are (i,b), "entry i replaced by the unused value b". Two of them, (i,b) and (j,c), are adjacent iff i = j. For i != j they have a common neighbour other than x iff b != c.
  So the stabiliser of x acts on the neighbours inside S_k x S_m. Suppose g fixes x and all its neighbours, and let u = (i,b). The line of u in position i is fixed pointwise. In a position j != i, the points of u's line
  with value c in E\{b} are fixed (each is the unique common neighbour, other than x, of u and (j,c)); so the line is preserved and its one remaining point is fixed. By connectedness g = 1.
- m = 1. This is the star graph Cay(S_n, {(0 i)}). There is no 4-cycle, and each path of length 2 lies in exactly one 6-cycle (checked, `extra.py`). So an automorphism fixing x and its neighbours fixes
  the neighbours of these too, hence is 1; the stabiliser of x embeds in S_k.

## Recomputed with independent code (`referee/`)
- `counts.py`: own transfer-matrix formula for E_a; 717 comparisons with brute force for n <= 7, no mismatch.
- Part 1: M is strictly largest at distance 1 for all 6 <= n <= 14, all k, r, types. The only ties or failures are at (4,3,2), (5,4,2), (5,4,3). Non-strict terms (m <= 7, r <= 8) are only (r,m,d,a) = (2,1,3,1), (3,1,4,1), as stated.
- k = n, 6 <= r <= 14: the termwise inequality fails only for r = 6 at types (4), (2,2) with a = 1; there the difference is positive for all n (constants 54, 52).
- `r45.py`: for r = 4, 5 the 3-cycles are the unique maximum for all n >= 8. The values 15, 90, 66, 246 at (5,4), (6,5), (7,4), (7,5) are taken by no other type.
- `groups.py` (nauty): all 1 <= r <= k <= n, 3 <= n <= 6. The exceptions are exactly (4,3,2): 1728, (4,4,3): 2((4!)^3 3!)^2, (5,5,3) and (6,6,3): 2(n!)^4, (6,6,4): 4(6!)^2.

## Remarks, not flaws
- (Y) is cited from an abstract; adding the short proof above would remove the dependence.
- Give the structure of the group for (4,3,2).
- The Lean file has only definitions and a statement with `sorry`.

## Prior art
`cloud/prior.py` returned nothing that names 2407.19745 on the trackers and GitHub. Most of its GitHub phrase queries, and a later retry, were refused by the rate limit. Zenodo, Palomar and Semantic Scholar were blocked.
Seven web searches found only Pan's paper with its two special cases, and no later solution. This is not proof of novelty.
