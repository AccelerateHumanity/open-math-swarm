# Environment for s10

- 4 CPUs, 15 GB memory, 48 GB free disk after setup, Linux.
- Setup: about 3 minutes (18:16:33 to 18:19:26 UTC), Lean 4.36.0 from GitHub, Mathlib's prebuilt files from this repository's `lab` release.
- Blocked hosts seen so far: cache.mathlib.org, api.semanticscholar.org, zenodo.org.
- Workflow tool: available; `cloud/papers.js` started with `agents: 10`.
- Pushing to `cloud/s10` works.
- Checker test: `run_tests.py` reports every case as expected (needs `~/.elan/bin` on PATH; the first call without it failed at once).
- 15 minutes in: 5 agents at once (one scout per batch, the only jobs that exist in this phase); load 3 to 4, 1.7 GB of memory used, so the machine is not the limit yet.
