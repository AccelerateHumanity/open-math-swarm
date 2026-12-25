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
