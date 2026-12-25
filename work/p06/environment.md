# Machine for session p06

- 4 CPUs (Xeon, 2.1 GHz), 15 GB memory, 48 GB disk free after setup.
- Setup: 143 seconds from start to "ready", using this repository's own copy of Mathlib's prebuilt files (cache.mathlib.org is blocked).
- Blocked hosts (proxy answers 403): arxiv.org, oeis.org, mathoverflow.net, zenodo.org, closedmath.com, api.semanticscholar.org, data.palomar-registry.org, cache.mathlib.org.
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org.
- Checker tests: all 9 cases as expected, 254 seconds while eight agents were working.
- Workflow tool: available. Eight agents run at once; the limit is the one set in cloud/papers.js (`agents`, default 8).
- Pushing to cloud/p06 works.
- No changes to the scripts so far.

## Early stop
The run was stopped at 09:07 UTC on request relayed from another session (usage cost), while five attacks and one
review were still open. Everything finished until then is saved.
