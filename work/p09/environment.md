# Environment of session p09

- 4 CPUs, 15 GB of memory, no swap assumed; 60 GB of disk free at the start, 48 GB after setup
- `cloud/setup.sh`: 173 seconds, using this repository's release copy of Mathlib's prebuilt files (Lean 4.36.0)
- Checker tests: all 9 cases as expected, 3 minutes while eight agents were running
- Blocked hosts (proxy answers 403): arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org,
  data.palomar-registry.org, cache.mathlib.org, release.lean-lang.org
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org
- Workflow tool available; 8 agents run at once (the script's own limit; all 8 scouts started immediately)
- Pushing to `cloud/p09` works
- One script had to be fixed, see below

## Change made to this session's copy of `cloud/prior.py`

The GitHub part of the lookup did not work here until 08:23 UTC: GraphQL is refused on this machine, and the REST fallback
is rejected (HTTP 422) unless each query says `is:issue` or `is:pull-request`. It also sent requests faster than GitHub's limit of
30 searches a minute, which is shared with other sessions on the same account. Fixed in `prior_py_fix.patch`: REST only,
one query for issues and one for pull requests, 6.5 seconds between searches, and a pause on a rate limit. Lookups
made before the fix reported GitHub as "no answer", so they are repeated at the end for every result.
Other sessions that use the unpatched script have the same gap.

Second change (08:43 UTC): an agent had patched the same line at the same time, which doubled the number of searches; merged.
The lookup now also warns when the text of an issue seems to contain a finished proof. Reason: issue 20178 of
the-omega-institute/trureturing is titled and listed as an open problem but holds a complete written proof further down, so
**a title that says "open problem" is not evidence that a conjecture is open**. Other sessions should read the full text of such issues.
