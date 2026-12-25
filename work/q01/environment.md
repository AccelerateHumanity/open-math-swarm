# Machine for slice q01

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start.
- Workflow tool: available; at most 8 agents run at once per workflow.
- Setup: elan, Lean 4.36.0 and Formal Conjectures were ready in 35 seconds. **Mathlib's prebuilt files could not be
  downloaded: `cache.mathlib.org` is blocked (proxy answers 403).** Mathlib is compiled from its GitHub source instead,
  started 06:35 UTC. That build was stopped at 06:46 UTC when this repository's
  release `lab` offered the prebuilt files: `cloud/setup.sh` then finished in about 90 seconds (06:46 to 06:48 UTC).
- Blocked for direct access: `cache.mathlib.org`, `reservoir.lean-lang.org`, `arxiv.org`, `export.arxiv.org`, `oeis.org`,
  `www.erdosproblems.com`, `mathoverflow.net`, `zenodo.org`, `data.palomar-registry.org`, `api.semanticscholar.org`,
  `api.crossref.org`, `api.openalex.org`, `en.wikipedia.org`, `huggingface.co`, `leanprover-community.github.io`.
- Working: `github.com` (git), `raw.githubusercontent.com`, `pypi.org`, GitHub issue search, and the WebSearch tool (extracts only).
- Consequence: the literature searches of this slice are weaker than intended. Zenodo, the Palomar registry and
  citation lists were not searched directly.

## Changes to the kit made here

- `setup.sh`: compile Mathlib from source when the cache host is blocked.
- `leancheck.py`: answer LEAN NOT READY while Mathlib is being compiled; `run.py`: two compute slots during that time.
- `prior.py`: GitHub's search now demands `is:issue` or `is:pull-request`; blocked hosts are reported as NOT SEARCHED at once.
- `swarm.js`: a paragraph about this machine's limits in every prompt; 8 agents at once instead of 16.
- Order: triage started before the checker tests, because these need the compiled Mathlib.
- Checker tests (after setup): all 9 cases as expected, 4 min 54 s while eight agents were working.

## After ten minutes

- Eight agents really run at once. The limit is the Workflow tool's own cap for this machine (8 per workflow), not memory
  (1 to 6 GB of 15 in use) and not the network. During the checker tests the load was about 9 on 4 CPUs, so Lean
  runs and computations share the CPUs: two Lean slots and three compute slots (`leancheck.py`, `run.py`).
- After 30 minutes the CPUs are the real limit: most of the eight agents were waiting for their own counterexample
  searches in the shared compute slots. A machine with more CPUs, or shorter searches, would speed up a slice most.
