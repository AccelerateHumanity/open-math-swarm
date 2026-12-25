# Environment of session p16

- 4 CPUs, 15 GB memory, about 48 GB free disk after setup.
- Setup: about 2.5 minutes. Lean came from GitHub releases; Mathlib's prebuilt files from this repository's release
  copy, because cache.mathlib.org is blocked.
- Checker self-test: all 9 cases as expected (4 minutes with three cases at once, while the agents were also running).
- Blocked hosts: arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org, data.palomar-registry.org,
  cache.mathlib.org. Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org.
  So Zenodo, the Palomar registry and Semantic Scholar were NOT searched for earlier solutions.
- Workflow tool: available. Push to `cloud/p16`: works.
- Agents at once: 8, the limit set in `cloud/papers.js` for a 4-CPU machine. Computations are capped at three at once
  by `cloud/run.py`, Lean checks at two by `cloud/leancheck.py`.
- The session was stopped early on request, at about 09:15 UTC; see the report for what stayed open.
