# Notes for the reviewers of slice q06

- Kourovka 8.8(b) (`Kourovka.«8.8».kourovka_8_8b`): an issue in lefttosolve2/open-math-agents (#324862, 2026-12-19)
  describes a single-file Lean proof of "the original catalogue theorem" (about 4 MB) and asks for a size allowance.
  It was found by the background cache filler after the triage agent had finished, so the triage result here
  (no_progress) did not take it into account. The proof was not seen or checked. Look at it before treating 8.8(b) as open.
- Other titles from lefttosolve2/open-math-agents that name targets of this slice (OeisA230241, OeisA81091,
  OeisA217703, OeisA253187, OeisA247824, OeisA7918, OeisA78680, OeisA230507) are reduction steps (R1.H2 and so on),
  as far as the titles show; they were not opened.
- GitHub issue and pull request search was refused by the rate limit for most of this run, so every literature
  search in this slice is incomplete on GitHub.
