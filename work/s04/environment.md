# Machine for s04

- 4 CPUs, 15 GB memory, about 48 GB disk free after setup
- Setup: about 3 minutes, Mathlib's prebuilt files from cache.mathlib.org
- Blocked hosts seen: zenodo.org, data.palomar-registry.org, api.semanticscholar.org
- Workflow tool available; six scouts started at once, limit set to 10 agents
- Checker self-test: all 9 cases as expected (`$HOME/.elan/bin` has to be on the PATH when `run_tests.py` is started by hand)
- After ten minutes: 8 agents active at once. The script's limit of 10 is not reached while only scouts and the first attacks are running; load average about 4 on 4 CPUs
