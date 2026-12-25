# Erdos1087.erdos_1087: literature check of the partial claim

Verdict: REFUTED as to status and priority. The elementary inequality is right, but the claim calls the problem open and
Pach-Tardos the best bound found, and public work from Dec 2026 contradicts both.

## Sources read (git clones or bulk copy; nothing built or run)
1. github.com/Ghuffy1/erdos-1087 (12 Dec 2026), W. Howe, G. Huffman, J. Kohlmeyer, L. Kruer, "Repeated distances in planar
   four-point sets". Claims a full proof: f(n) = n^(3+o(1)) and isosceles count O(n^(2+eps)). It has a Lean 4.34.1 project
   whose `Erdos1087.erdos_1087` has the same statement as our target. Read: README, statement files, bridge, ProofGuide,
   NOTICE, and roughly the first half of the TeX paper. A text scan of all .lean files finds no sorry, axiom or
   native_decide. The authors' committed logs show a complete build and only propext, Classical.choice, Quot.sound;
   the input hashes match the files.
   NOT done: no compile or kernel check here, and the proof was not refereed. The authors report no independent human check.
2. github.com/Wewan123/Erdos_1087_Publication (10 Dec 2026), W. Wan. Abstract and introduction read: isosceles count
   O(n^(17/8) (log 2n)^(1/8)), so f(n) = O(n^(25/8) (log 2n)^(1/8)). Exponent 3.125 beats the claim's 3.137. Proof not checked.
3. github.com/markprizmic1-source/preprints, erdos-1087 (first pages read; last commit 24 Dec 2026, cited by source 1 on
   12 Dec). Same sandwich and equivalence, and f(n) << n^3.1359 via Katz-Tardos 2004, also better than Pach-Tardos.
4. github.com/victormunoz/erdos-1087 (last commit 21 Dec 2026). Same sandwich, equivalence and exponent 3.1365 as the claim.
   It says itself that this is not a new record.
5. M. Charalambides, arXiv:1211.1776 (2012): the same two-term split (isosceles + Guth-Katz) for distinct-distance subsets.
6. PR 5859 head commit: only formalizes the problem, as claimed (its open/closed state was not checked).

## Consequences
- "equivalent to the open question": the equivalence is fine; "open" is contradicted by source 1, subject to a kernel check.
- "The searches found no newer improvement": sources 1, 2 and 3 are newer or better.
- The reduction and the 3.137 bound were already published for this exact problem (sources 3, 4).

## Mathematics
The sandwich, the equivalence and (11e-3)/(5e-1) = 2.1365 are correct by hand check.

## Not opened
erdosproblems.com, Zenodo, Palomar, Pach-Tardos 2002 and Katz-Tardos 2004 (search extracts or secondary citations only),
Erdos-Purdy 1971. GitHub issue and pull request search was rate limited.

## Next step
Check source 1 in an isolated build: compile it and compare its statement with the Formal Conjectures one. Do not spend effort
on the target as an open problem before that.
