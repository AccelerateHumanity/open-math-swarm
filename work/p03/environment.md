# Machine used for session p03

- 4 CPUs, 15 GB of memory, about 48 GB of disk free after setup.
- Setup took 3 min 54 s with this repository's copy of Mathlib's prebuilt files (Lean 4.36.0).
- Blocked hosts (proxy answers 403): arxiv.org, cache.mathlib.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, data.palomar-registry.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy), pypi.org.
- Workflow tool: available. The script starts at most 8 agents at once, and all 8 scouts started together.
- Checker tests: all 9 cases as expected, 5 min 18 s on a cold file cache while 8 agents were running.
- Pushing to the branch cloud/p03 works.
