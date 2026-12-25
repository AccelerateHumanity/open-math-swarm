# Prior-art check for slice q09 (25 December 2026)

During triage `cloud/prior.py` often got no answer from GitHub (shared search limit). A second check covered all 72 targets:

- **Trackers** (`cloud/known.json.gz`): no entry for any target.
- **Formal Conjectures**: the 40 files are the same on the current main branch as at our pinned commit. All pull request
  branches the server offers were fetched with git, and the versions of the 40 files in commits since 15 September 2026 were
  scanned: every version that contains a target still has it open and with `sorry`. Older commits were seen by title only.
- **Open Math Agents** (file list of its main branch): no complete proof file (`proofs/NAME.lean`) for any target, only
  reductions and proofs of steps. Its unmerged pull requests were not checked systematically.
- **GitHub issues and pull requests everywhere else**, searched by namespace or statement name: no hit that, by its title,
  settles a target. Hits were judged by title unless stated otherwise in the item files.
- **Not searched**: Zenodo and the Palomar registry (blocked). OEIS and most other web pages were seen only as search extracts.

Settled statements in these files that are not targets: `OeisA92243.conjecture1` (issue 8403, pull request 8626, Open Math Agents
1002; the value was already in the OEIS table), and the incompatibility of `OeisA120424.conjecture1` and `conjecture2`
(arXiv:2608.11941, Appendix A; pull request 8210), which settles neither one alone.
