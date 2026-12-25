# Environment of session p07

- CPUs: 4; memory: 15 GB; free disk: 60 GB before setup, 48 GB after
- Setup: 232 seconds, without errors. Mathlib's prebuilt files came from this repository's release copy, because
  `cache.mathlib.org` is blocked; Lean 4.36.0 came from GitHub.
- Checker tests: all nine cases as expected (5 min 49 s with eight agents running). `run_tests.py` needs
  `$HOME/.elan/bin` in PATH; the first call failed only because of that. `cloud/leancheck.py` sets it itself.
- Workflow tool: available.
- Push to `cloud/p07`: works.
- Blocked hosts (HTTP 403 from the proxy): arxiv.org, export.arxiv.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, data.palomar-registry.org, closedmath.com, cache.mathlib.org
- Reachable: github.com, pypi.org, storage.googleapis.com (arXiv's bulk copy)
- Agents at once: eight, the limit set in `cloud/papers.js`; all eight really ran together from the first minute
  (load average 4 to 8 on 4 CPUs, 14 GB of memory still available), so the limit is the script's, not the machine's.
- GitHub lookups: GraphQL is refused here, so `cloud/prior.py` fell back to the REST search (30 a minute for the whole
  account, shared with other sessions), and from 07:30 to about 07:55 UTC some lookups ended with "no answer". Changed in
  this session's copy of `cloud/prior.py`: no GraphQL attempt; each query waits for free quota, at most three minutes per
  call, then says NOT SEARCHED; every single answer is kept, so a repeated call goes on where the last one stopped.
  Lookups missed by the agents are repeated at the end for the results that matter.
- `cloud/prior.py` also saves the full text of each matching issue or pull request now, because single issues of other
  repositories cannot be opened here; one of them held an earlier refutation of a conjecture settled in this session.
