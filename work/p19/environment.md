# Machine for session p19

- 4 CPUs, 15 GB memory, no swap, about 48 GB of disk free after setup.
- Setup took 2 min 38 s with the prebuilt files from this repository's release.
- Blocked hosts (HTTP 403 from the network rules): cache.mathlib.org, arxiv.org, oeis.org, mathoverflow.net,
  zenodo.org, data.palomar-registry.org, api.semanticscholar.org. Reachable: GitHub, PyPI, storage.googleapis.com
  (arXiv's bulk copy).
- The Workflow tool is available. Pushing to the branch `cloud/p19` works.
- Checker test: all 9 cases as expected (2 min 7 s, three cases at a time).
- `cloud/prior.py` changed on this machine only: GitHub refuses GraphQL here and limits REST searches, so many early
  GitHub lookups got no answer (shown as such). Now REST only, 5 s apart, issues and pull requests asked separately.
- Agents at once: up to 7 observed (one per batch). The cap is 8, set in cloud/papers.js; processor and memory
  were mostly idle, so the number of scouted batches and conjectures is what limits it here.
