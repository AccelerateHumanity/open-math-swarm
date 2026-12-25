# Machine for slice q04

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start.
- Workflow tool: available (cap of 8 agents at once set in cloud/swarm.js).
- Setup: `cloud/setup.sh` finished in 2 min 22 s with the prebuilt files from this repository's `lab` release.
- Blocked (proxy answers 403): `cache.mathlib.org`, `arxiv.org`, `export.arxiv.org`, `oeis.org`, `www.erdosproblems.com`,
  `zenodo.org`, `data.palomar-registry.org`, `api.semanticscholar.org`, `en.wikipedia.org`, `api.crossref.org`.
- Working: `github.com` (git), `raw.githubusercontent.com`, `pypi.org`, `storage.googleapis.com`.
- GitHub GraphQL search in `cloud/prior.py` hit the account's rate limit at the start; it falls back to the REST search.
- A blobless clone of google-deepmind/formal-conjectures main was made by hand under the lab folder (`fc-main`),
  with pull requests 8966, 10480, 5423, 7716 fetched as branches `pr/N`; `setup.sh` does not create it.
- Checker tests: all 9 cases as expected (4 min 21 s while eight agents were working). The first try failed only
  because `lake` was not on PATH in that shell; `export PATH=$HOME/.elan/bin:$PATH` fixed it.

## After ten minutes

- Eight agents run at once (the scheduler cap in `cloud/swarm.js`). Load average 3 to 7.5 on 4 CPUs after 15 minutes (Lean runs and computations share the CPUs); memory not limiting (1 to 2 GB in use).
- Workflow: 46 agents, about 57 minutes, no errors; every one of the 40 problem files has a result.
