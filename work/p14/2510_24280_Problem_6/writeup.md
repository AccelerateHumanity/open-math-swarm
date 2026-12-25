# arXiv:2510.24280v2, Problem 6: already solved (by others), answer no

**Source.** A. Bhagat, T. Kulkarni, U. Larsson, D. Murali, *Tie-breaking in self interest cumulative
subtraction games*, arXiv:2510.24280v2, Section 6; outcome function: Definition 2.

**Statement.** "Is it true that no player can have a positive discrepancy by going from AvF or FvA to AvA?"
That is: o^i_AvA(h) <= o^i_X(h) for every finite non-empty set S of positive integers, every h >= 0,
i = 1, 2 and X in {AvF, FvA}. The authors write that experiments point towards yes.

**Verdict: already solved; the answer is no, for both AvF and FvA.** A Lean 4 file in the public repository
https://github.com/the-omega-institute/trureturing refutes it:
`D5/S0/Certificates/SelfInterestConventionDeviationGain.lean`, theorem
`both_deviations_refute_no_positive_discrepancy`. It is in the repository's history on 10 September 2026
(commit 4343864), and unchanged at commit fdea015 (25 December 2026). We claim no priority.
Its witness is S = {7, 12, 13, 38, 50}:

- h = 122: AvF = (64, 57), AvA = (64, 58). The second player gains 1 by turning antagonistic.
- h = 172: FvA = (107, 64), AvA = (108, 64). The first player gains 1 by turning antagonistic.

We read that file. Its recurrence theorem matches Definition 2, it has no `sorry` and adds no axiom, and it
bounds exactly the player who changes convention. We did not compile it.

## Our check and further examples

`verify.py` transcribes Definition 2 literally; `python3 verify.py 7,12,13,38,50 172` reproduces the values
above. `search.cpp` is a separate table-based program. Both programs also give smaller examples, found after
or independently of the solution above; they add no new answer to the question:

- S = {4, 7, 18, 34}: at h = 85, AvF = (43, 41) and AvA = (43, 42); at h = 119, FvA = (75, 43) and
  AvA = (76, 43). So one four-element set refutes both halves.
- S = {3, 5, 17, 25}, h = 166: AvF = (85, 80), AvA = (85, 81) (the scout's example).
- S = {4, 7, 17, 26, 29}, h = 71: AvF = (37, 33), AvA = (37, 34). This is the smallest heap we
  found; we did not prove that it is the smallest possible.

No violation was found for |S| = 2 (max S <= 150) or |S| = 3 (max S <= 110), heaps up to 1500, gcd(S) = 1
(a common factor only rescales the game). This is evidence, not a proof: whether the statement holds for
three-element sets is, as far as we know, open.

**Lean.** No file of ours was submitted, because the statement is already settled.

**Not searched or not opened.** Zenodo, the Palomar registry and Semantic Scholar (blocked); GitHub keyword search
(rate limit); the texts of the GitHub issues and pull requests (no API access), whose files we read through git.
The authors' announced follow-up, *Discrepancies in various 2-player self-interest cumulative subtraction games*,
was not found.

**References.** arXiv:2510.24280v2; the repository file above. Related, on Conjecture 4 only:
lefttosolve2/open-math-agents pull requests 24493 and 169694; the-omega-institute/trureturing pull request 8538.
