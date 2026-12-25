# Machine for session p19

- 4 CPUs, 15 GB memory, no swap, about 48 GB of disk free after setup.
- Setup took 2 min 38 s with the prebuilt files from this repository's release.
- Blocked hosts (HTTP 403 from the network rules): cache.mathlib.org, arxiv.org, oeis.org, mathoverflow.net,
  zenodo.org, data.palomar-registry.org, api.semanticscholar.org. Reachable: GitHub, PyPI, storage.googleapis.com
  (arXiv's bulk copy).
- The Workflow tool is available. Pushing to the branch `cloud/p19` works.
- Checker test: all 9 cases as expected (2 min 7 s, three cases at a time).
