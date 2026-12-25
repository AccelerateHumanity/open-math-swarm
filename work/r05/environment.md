# Machine for r05

- 4 CPUs, 15 GB memory, no swap, about 49 GB free disk after setup.
- `cloud/setup.sh` took about 3 minutes (Lean 4.36.0 from GitHub; Mathlib files from this repository's `lab` release).
- Blocked hosts seen so far: cache.mathlib.org, zenodo.org, data.palomar-registry.org, api.semanticscholar.org.
- The Workflow tool is available. `cloud/papers.js` was started unchanged with `cloud/run/r05.json` (10 conjectures, 3 routes each).
- Pushing works to `cloud/r05`.
- Checker test: all 9 cases as expected (2 min 14 s with agents running). `lake` must be on the PATH (`$HOME/.elan/bin`) when `checker/run_tests.py` is called directly.
- After 13 minutes: 11 agents started, 3 finished, so 8 run at once although `cloud/run/r05.json` asks for 10. The likely limit is the Workflow tool's own cap on a 4-CPU machine, not memory (14 GB still available). All 4 CPUs are busy with the agents' computations.
