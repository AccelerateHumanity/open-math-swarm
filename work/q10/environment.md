# Machine for slice q10

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start.
- Workflow tool: available; at most 8 agents run at once per workflow.
- Setup: 2 min 38 s with the prebuilt files published as this repository's release `lab` (`cache.mathlib.org` is blocked).
- Blocked for direct access (proxy answers 403): `cache.mathlib.org`, `reservoir.lean-lang.org`, `arxiv.org`, `oeis.org`,
  `www.erdosproblems.com`, `zenodo.org`, `data.palomar-registry.org`, `api.semanticscholar.org`.
- Working: `github.com` (git), arXiv's bulk copy on `storage.googleapis.com`, and the pushes to `cloud/q10`.
- Consequence: Zenodo, the Palomar registry and citation lists were not searched directly, so the literature
  searches of this slice are weaker than intended.
- Order: the workflow was started before setup and the checker tests had finished.
- Checker tests (after setup): all 9 cases as expected, 2 min 41 s while eight agents were working.
- GitHub search from `cloud/prior.py` hit GitHub's rate limits within the first minutes (secondary rate limit and
  hourly limit for the account), so some lookups returned "no answer". The answers are cached for 12 hours, and the
  local trackers (`cloud/known.json.gz`) are not affected.

## After ten minutes

- Eight agents really run at once: the limit is the Workflow tool's cap (8 per workflow). Load about 6 on 4 CPUs,
  1 GB of 15 GB memory in use. Shared limits: the CPUs (Lean and computations) and GitHub's search rate limit.

## Stopped early

- The workflow was stopped about 1 h 30 min after it started, at a request (relayed by another session) to save usage.
  39 of 40 problem files have a triage result; the solve and referee steps were partly done.
