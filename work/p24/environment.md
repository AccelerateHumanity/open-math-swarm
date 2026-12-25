# Machine for session p24

- 4 CPUs, 15 GB memory, 49 GB free disk after setup.
- `cloud/setup.sh` took 2 min 14 s (08:40:17 to 08:42:31 UTC, 2026-12-25), with the prebuilt files from this repository's `lab` release.
- Workflow tool: available. `cloud/papers.js` was started with six batches (f009, f019, f029, g003, g013, g023), models as named in the script.
- Blocked hosts (HTTP 403 from the proxy): cache.mathlib.org, arxiv.org, oeis.org, mathoverflow.net, zenodo.org, data.palomar-registry.org, api.semanticscholar.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy), pypi.org.
- Checker test: `checker/run_tests.py` reports all 9 cases as expected (2 min 7 s). It needs `$HOME/.elan/bin` on the PATH; `cloud/leancheck.py` adds that itself.
- Pushing to `cloud/p24` works.
- Agents at once: 8, the limit set in `cloud/papers.js`.
