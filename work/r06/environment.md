# Machine

- 4 CPUs, 15 GB memory, about 49 GB disk free after setup.
- `cloud/setup.sh`: 2 min 50 s with the prebuilt files.
- Checker self-test (`checker/run_tests.py`): all 9 cases as expected, 6 min 10 s while the agents were running.
- Blocked hosts seen so far: data.palomar-registry.org, zenodo.org, api.semanticscholar.org.
- Workflow tool: available. Pushing to `cloud/r06` works.
- Agents: the slice allows 10 at once (30 attack agents in total, three routes for each of 10 conjectures).
  The load average was about 10 on 4 CPUs after a quarter of an hour, so CPU is the limit, not memory.
- Measured after 15 minutes: 8 agents running at once (11 started, 3 finished), although the slice asks for 10. The script itself would allow
  10, so the limit comes from the Workflow tool; what sets it was not determined.
