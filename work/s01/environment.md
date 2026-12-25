# Environment, session s01

- 4 CPUs, 15 GB of memory, 48 GB of disk free after setup
- Setup (`cloud/setup.sh`): 2 min 49 s (18:15:35 to 18:18:24 UTC); Lean 4.36.0 from GitHub, Mathlib's prebuilt files from the release of this repository
- Blocked hosts seen so far: cache.mathlib.org (replaced by the release copy), data.palomar-registry.org, zenodo.org, api.semanticscholar.org
- Workflow tool: available; `cloud/papers.js` started with `agents: 10`
- Pushing to `cloud/s01` works
- Checker test: all 9 cases as expected, 2 min 4 s (`$HOME/.elan/bin` must be on the PATH for `checker/run_tests.py`)
