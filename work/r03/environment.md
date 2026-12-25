# Machine for r03

- 4 CPUs, 15 GB memory, no swap; about 49 GB disk free after setup.
- `cloud/setup.sh`: 2 min 46 s, with the prebuilt Mathlib files.
- Blocked hosts seen so far: zenodo.org, api.semanticscholar.org, data.palomar-registry.org (HTTP 403 at the proxy).
- The Workflow tool is available; pushing to `cloud/r03` works.
- Checker tests: all 9 cases as expected (1 min 44 s). `lake` must be on the PATH (`$HOME/.elan/bin`) to run `checker/run_tests.py` by hand.
- 8 agents run at once, although `agents` is set to 10: the Workflow tool itself appears to be the limit. After ten minutes: load 3.3 on 4 CPUs, 6 of 15 GB memory in use.
