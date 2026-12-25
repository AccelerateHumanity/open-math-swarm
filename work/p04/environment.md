# Machine for session p04

- 4 CPUs (x86-64, 2.1 GHz), 15 GB memory, no swap relied on, about 49 GB disk free after setup.
- `cloud/setup.sh` took 3 min 53 s (Lean v4.36.0 from GitHub, Mathlib's prebuilt files from this repository's release).
- Hosts refused by the network rules: arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org,
  cache.mathlib.org, releases.lean-lang.org, data.palomar-registry.org.
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org.
- Workflow tool: available. Eight agents run at once (the limit set in `cloud/papers.js`).
- Pushes to `cloud/p04` are accepted.
- Checker tests: all 9 cases as expected (5 min 57 s with eight agents working at the same time).
- Agents at once: 8 throughout (the script's limit); the load average stayed between 3.5 and 6.7 on 4 CPUs, memory was never short.
- The run was stopped early at 09:04 UTC at the project owner's request (usage), with seven attacks and one referee still open.
- Script note: the second ("opposite side") attack uses the same folder as the first one, so it can find the first result.json and return "duplicate" (2607.27702), or overwrite it (2606.01919, whose new result keeps the first finding).
