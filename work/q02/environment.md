# Machine for slice q02

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk free at the start.
- Workflow tool: available; at most 8 agents run at once per workflow.
- Setup: Lean 4.36.0 and Formal Conjectures ready in under a minute; Mathlib's prebuilt files taken from this repository's
  release `lab`, because `cache.mathlib.org` is blocked.
- Blocked for direct access: `arxiv.org`, `export.arxiv.org`, `oeis.org`, `www.erdosproblems.com`, `zenodo.org`,
  `data.palomar-registry.org`, `cache.mathlib.org`. arXiv papers are read from the public bulk copy (`cloud/paper.py`).
- Working: GitHub (git and issue search, a few searches a minute), `pypi.org`, and the WebSearch tool.
- Consequence: Zenodo, the Palomar registry and citation lists could not be searched directly.
