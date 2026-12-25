# Machine for session p01

- 4 CPUs, 15 GB of memory (no swap), 60 GB of disk free at the start, 48 GB after setup.
- Setup: 2 min 43 s (07:28:34 to 07:31:17 UTC). `cloud/setup.sh` worked without changes.
- `cache.mathlib.org` is blocked, so Mathlib's prebuilt files came from this repository's `lab` release
  (both checksums OK); Lean 4.36.0 came from its GitHub release.
- Other blocked hosts seen so far (HTTP 403 from the network rules): `data.palomar-registry.org`, `zenodo.org`,
  `api.semanticscholar.org`. Their content was not available to `cloud/prior.py`.
- Checker self-test (`checker/run_tests.py`): all 9 cases as expected, 5 min 38 s while the agents were running.
- Workflow tool available. Agents really running at once: 8, which is the limit set in `cloud/papers.js`
  (measured nine minutes after the start: 8 open, the ninth scout waiting in the queue). The script's own limit
  is what binds; memory is not short (about 1 GB used), the CPU load average was around 9.
- Pushes to the branch `cloud/p01` are accepted.
- Change made to this session's copy of `cloud/prior.py` (`prior.py.patch`, not on main): GraphQL is refused here, and the
  fallback to GitHub's REST search ran into its limit of 30 requests a minute (HTTP 403), so many lookups before
  08:03 UTC returned no answer from GitHub. The limit is per account and shared with other sessions: it was used up
  15 seconds after each reset. The changed script waits for the reset and retries. The scouts of c000, c009, c018, c027,
  c036 and c054 ran before the change, so their GitHub checks are incomplete.
- Some agents started on Opus 5.6 were moved to Opus 5.5 while running; no other model was used.
