# Machine for slice q02

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk free at the start.
- Workflow tool: available; at most 8 agents run at once per workflow.
- Setup: Lean 4.36.0 and Formal Conjectures ready in under a minute; Mathlib's prebuilt files taken from this repository's
  release `lab`, because `cache.mathlib.org` is blocked.
- Blocked for direct access: `arxiv.org`, `export.arxiv.org`, `oeis.org`, `www.erdosproblems.com`, `zenodo.org`,
  `data.palomar-registry.org`, `cache.mathlib.org`. arXiv papers are read from the public bulk copy (`cloud/paper.py`).
- Working: GitHub (git and issue search, a few searches a minute), `pypi.org`, and the WebSearch tool.
- Consequence: Zenodo, the Palomar registry and citation lists could not be searched directly.
- Checker tests: all 9 cases as expected, 2 min 12 s while eight agents were working.

## After ten minutes

- Eight agents really run at once: the Workflow tool's own cap on this machine. The load average is about 5 on 4 CPUs and
  memory is not a limit.
- GitHub's issue search is sometimes rate-limited (30 requests a minute, shared by all sessions of the account).

## End of the run

- Workflow finished at about 09:05 UTC (88 minutes): 59 agents, 58 with a result. One referee (literature review of the
  Kourovka 17.41a partial result) stopped on the account's usage limit and was not run again, because the project owner
  asked for this run to end.
- No proof was submitted to the Lean checker in this slice.
