# Machine for session p04

- 4 CPUs (x86-64, 2.1 GHz), 15 GB memory, no swap relied on, about 49 GB disk free after setup.
- `cloud/setup.sh` took 3 min 53 s (Lean v4.36.0 from GitHub, Mathlib's prebuilt files from this repository's release).
- Hosts refused by the network rules: arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org,
  cache.mathlib.org, releases.lean-lang.org, data.palomar-registry.org.
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org.
- Workflow tool: available. Eight agents run at once (the limit set in `cloud/papers.js`).
- Pushes to `cloud/p04` are accepted.
- Checker tests: all 9 cases as expected (5 min 57 s with eight agents working at the same time).
