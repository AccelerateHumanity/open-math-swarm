# Environment of session p21

- 4 CPUs (Intel Xeon, 2.10 GHz), 15 GB of memory, 49 GB free disk after setup, Linux x86_64.
- `cloud/setup.sh`: about 3 minutes (08:21:10 to 08:24:04 UTC). Lean 4.36.0 came from GitHub, Mathlib's
  prebuilt files from the `lab` release of this repository.
- Checker: `checker/run_tests.py` reports all 9 cases as expected (about 3 minutes while the scouts were
  running). It needs `$HOME/.elan/bin` on the PATH; without it, it stops at once with "No such file: lake".
- Blocked hosts (proxy answers 403): arxiv.org, export.arxiv.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, api.crossref.org, cache.mathlib.org, releases.lean-lang.org, data.palomar-registry.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy; `cloud/paper.py` works), pypi.org.
- The Workflow tool is available. Pushing to the branch `cloud/p21` works.
- Agents: the script keeps 8 at once and that many really run. The 4 CPUs are the limit (load 3 to 6);
  at most 3 computations and 2 Lean checks run at the same time. Memory and disk are not a limit.
