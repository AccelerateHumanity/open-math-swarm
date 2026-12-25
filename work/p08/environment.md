# Machine for session p08

- 4 CPUs (x86-64, 2.1 GHz), 15 GB memory, no swap; 49 GB disk free after setup.
- Setup took 2 min 45 s (07:30:38 to 07:33:22 UTC). Lean 4.36.0 came from GitHub and Mathlib's prebuilt
  files from this repository's release `lab`, because the usual hosts are blocked.
- Blocked hosts (proxy answers 403): arxiv.org, export.arxiv.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, data.palomar-registry.org, closedmath.com, cache.mathlib.org,
  release.lean-lang.org, reservoir.lean-lang.org. Reachable: github.com, storage.googleapis.com, pypi.org.
- Checker test (`checker/run_tests.py`): all 9 cases as expected, 2 min 40 s while the agents were running.
  It needs `$HOME/.elan/bin` on the PATH; without it the script stops with "No such file or directory: lake".
- Workflow tool available. The script starts at most 8 agents at once.
- Pushing to the branch `cloud/p08` works.

## Change made to this session's copy of the kit

`cloud/prior.py` (not pushed: only `work/p08/` is saved to the branch). The script expects GitHub's GraphQL
search, which this environment refuses, and then fell back to REST search with 0.5 s between calls. REST
search allows 30 requests a minute for the whole account, probably shared with the other sessions, so many
searches failed. Now: no GraphQL attempt, 3 s between REST requests, and after a limit error all GitHub
searches here pause for a minute and answer "NOT SEARCHED, run this again" instead of hammering.

Consequence: scouts that ran before 07:52 UTC have incomplete GitHub searches; they say so in `status_check`.

Second change to `cloud/prior.py`: it also lists the files that the public repository
lefttosolve2/open-math-agents holds for a paper (git copy of its main branch of 25 December 2026, no search quota
needed). Many papers of the batches c034, c052 and c070 already have merged proofs there. Scouts and attacks
that ran before 08:03 UTC did not see this list.
