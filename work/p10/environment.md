# Machine for p10

- 4 CPUs, 15 GB memory, no swap; about 49 GB disk free after setup.
- `cloud/setup.sh` took 4 minutes: Lean v4.36.0 taken from GitHub, Mathlib's prebuilt files unpacked from this repository's release.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy).
- Blocked by the network setting (HTTP 403 at the proxy): arxiv.org, export.arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org, data.palomar-registry.org, cache.mathlib.org, releases.lean-lang.org. WebSearch gives extracts only.
- Checker test: `checker/run_tests.py`, all 9 cases as expected, 6.5 minutes while eight agents were running.
- Workflow tool available: `cloud/papers.js` with 8 batches; 8 agents run at once (the limit set in the script).
- Pushing to `cloud/p10` works.
- No changes to the scripts in `cloud/`.
- The run was stopped at 09:02 UTC at the project owner's request (relayed by another session) to save usage; items still open then are listed in the final report.
