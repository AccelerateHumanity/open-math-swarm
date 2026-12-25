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
- `cloud/prior.py` changed locally at 08:03 UTC (not committed): GraphQL search is refused here, and its fallback used up GitHub's
  limit of 30 searches a minute, so several early lookups came back empty with an error. Now it skips GraphQL and waits
  4.5 seconds between searches. Lookups for settled conjectures are repeated at the end.
- `cloud/leancheck.py --probe` changed locally (not committed): one probe grew to 13 GB and was killed for lack of memory together with two others. A first fix (`lean -M 6000`, about 08:07 to 08:11 UTC) was wrong and made every probe fail, because Lean counts the mapped Mathlib files; submissions were not affected. Now a probe is stopped when its private memory passes 8 GB; tested with a normal and an oversized file.
- Stopped at about 09:05 UTC on request, with two attacks open (2411.02667 Conjecture 13; second attempt at 2406.12941 Conjecture 2.10).
