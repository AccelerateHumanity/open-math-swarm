# Machine for session p15

- 4 CPUs, 15 GB memory, 60 GB free disk before setup, 48 GB after.
- `cloud/setup.sh`: about 3 minutes (07:43:49 to 07:46:54 UTC). Mathlib's prebuilt files came from this repository's
  release, because cache.mathlib.org is blocked.
- Checker: `checker/run_tests.py` reports all 9 cases as expected (2 min 25 s, with seven agents running).
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy).
- Blocked (HTTP 403 from the proxy): arxiv.org, oeis.org, mathoverflow.net, cache.mathlib.org, zenodo.org,
  api.semanticscholar.org, data.palomar-registry.org.
- Workflow tool: available. `cloud/papers.js` started unmodified at 07:43 UTC, with its limit of 8 agents at once.
- Agents at once: 7 at the start (one per batch), then 8. The limit is the setting in `cloud/papers.js`, not memory (14 GB available with 8 running).
