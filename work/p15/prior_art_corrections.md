# Corrections to prior art (found by the session lead)

GitHub's search limit made many of the agents' lookups fail, so results were compared directly with public trackers.
The statements below overrule "resolves_open_problem" in any review file.

- **arXiv:2410.17057, Conjecture 3.30**: ALREADY PROVED in the-omega-institute/trureturing, `Problems/zhao-vincular-stack-sorting-schroeder.md`
  and `D5/S3/Combinatorics/VincularStack/VincularStackSort.lean` (theorem `result`). Our Lean proof is a second, later proof, not a first one.
- **arXiv:2410.17057, Conjecture 5.1**: ALREADY PROVED in the same repository, `Problems/zhao-vincular-stack-three-sorting-classes.md`
  and `VincularStackThree.lean` (theorem `result`).
- Two further enumerations from Table 4 of that paper are proved there as well.

We read these files' descriptions of what they prove; we did not compile them.

## What was not searched

- GitHub's search limit is shared by all sessions of the account and was used up most of the time. For lean4human (about 7,600 repositories,
  one per problem; it settled arXiv:2604.08724 Conjecture II) only the words "Gutev" and "Dumas" got an answer (no match).
  Every "resolves_open_problem" label here must be checked against it before publication.
- Zenodo, Semantic Scholar and the Palomar registry are blocked on this machine.
- the-omega-institute/trureturing: its complete `Problems/` list was searched for the arXiv number of every paper in our batches.
