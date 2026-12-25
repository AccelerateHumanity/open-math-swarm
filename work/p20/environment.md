# Environment of session p20

- 4 CPUs, 15 GB memory, no swap, about 49 GB disk free after setup.
- Setup: finished without errors in under 3 minutes (07:44:05 to 07:46:39 UTC). Lean 4.36.0 came from GitHub and
  Mathlib's prebuilt files from this repository's release.
- Checker tests: all 9 cases as expected, in 3 min 25 s while the scouts were running. `checker/run_tests.py` needs
  `$HOME/.elan/bin` on the PATH; the first call failed because `lake` was not found (`cloud/leancheck.py` sets the PATH itself).
- Blocked hosts seen: arxiv.org, export.arxiv.org, oeis.org, closedmath.com, cache.mathlib.org, zenodo.org,
  data.palomar-registry.org, api.semanticscholar.org. Reachable: GitHub, storage.googleapis.com (arXiv bulk copy), pypi.org.
- Pushing to `cloud/p20` works.
- The Workflow tool is available. `cloud/papers.js` was used unchanged.
- Eight agents run at once (seven while the scouts started). The limit is the scheduler in `cloud/papers.js` (8 on a 4-CPU
  machine), not memory: after 15 minutes the load was 0.5 to 6 and 14 GB were available.
