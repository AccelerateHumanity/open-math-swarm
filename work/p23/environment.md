# Machine for p23

- 4 CPUs, 15 GB memory, about 49 GB free disk after setup, Linux x86_64.
- Setup took 159 seconds. Lean 4.36.0 came from GitHub; Mathlib's prebuilt files came from this repository's `lab` release.
- Blocked hosts (proxy answers 403): cache.mathlib.org, arxiv.org, export.arxiv.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, closedmath.com, data.palomar-registry.org, reservoir.lean-lang.org.
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org.
- The Workflow tool is available; `cloud/papers.js` ran unchanged.
- Pushing to `cloud/p23` works.
- `checker/run_tests.py` needs `$HOME/.elan/bin` on the PATH; without it, it stops with "No such file or directory: 'lake'".
- Checker test: all nine cases as expected (2 minutes, with the workflow running).
- Agents at once: 8, the limit set in `cloud/papers.js`. After ten minutes the load average was about 2.6 on 4 CPUs, and memory was not a limit.
- The run was stopped early, about 35 minutes in, at the project owner's request to save usage. Six attacks and two reviews were still running.
