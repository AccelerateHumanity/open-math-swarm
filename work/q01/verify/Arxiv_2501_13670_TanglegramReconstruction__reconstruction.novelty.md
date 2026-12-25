# TanglegramReconstruction.reconstruction, literature lens: not refuted

Claim checked: partial only. Multideck collisions at sizes 3-6 (4 pairs at size 6), none at 7, 8, 9; the question stays open.

## Literature
- No resolution of the general question found in about 13 web searches. Known: arXiv 2501.13670 (Discrete Appl. Math. 378 (2026) 647-661)
  proves the case with a caterpillar on at least one side. v1 says n >= 5, v2 says n >= 6 and that 6 is best possible.
- No contradiction with that theorem. The claim's size-5 pairs do have caterpillar sides (consistent with v2, not v1);
  by inspection none of the four size-6 pairs has one.
- Size 6: a Pith page (AI-generated review, seen as search extract) says there are four size-6 pairs with equal multidecks, all with
  non-caterpillar trees. This matches the claim's count. The paper itself was not opened, so the attribution of the size-6 failure
  to the paper is second-hand.
- Class counts 1, 1, 2, 13, 114, 1509, 25595, 535753, 13305590, 382728552 agree with Billey-Konvalinka-Matsen (arXiv 1507.04976, search extract);
  count.py reproduces them (run here).

## Prior art the claim missed
https://github.com/utkuokur/binary_trees_and_tanglegrams (by a coauthor of the paper; cloned at 38cc2b3 and read, not run).
- Notebook output for size 5: 114 classes, 7 pairs with equal DECKS, exactly 3 of them with equal MULTIDECKS, of tree types
  (caterpillar, caterpillar), (caterpillar, other), (other, caterpillar). This matches the claim's 3 pairs in number and tree types.
- tangle_exp_time_but_faster.py (added 22 Sep 2026) is an exact search for such pairs, default n = 7. No output for n >= 6 is
  published there, but the coauthors may already know the size-7 result. The size 7 check should not be presented as a first.
No published result for sizes 7, 8 or 9 was found.

## Method, read only
The deck hash is computed from isomorphism-invariant card hashes, so equal multidecks force equal deck hashes; no collision therefore
proves no counterexample, provided the class list is complete. Completeness is supported by the class count matching the formula.

## Not verified
- Nothing in the enumeration was rerun: the shared compute queue had no free slot in four attempts. My script
  /home/user/open-math-swarm/work/q01/scratch/verify/tangle_pairs.py (direct check of the four size-6 pairs) was not executed.
  Sizes 7, 8, 9 rest on the claimant's runs.
- Not opened: arXiv, ScienceDirect, OEIS, Pith, Zenodo, Palomar, Semantic Scholar (search extracts at most); GitHub issues 4086 and 4095
  (API rate limited; only the title of 4086 and extracts of 4095 seen). PR 11459 was read through git: it adds the statement and the
  supporting tree and tanglegram definitions, no proof.
