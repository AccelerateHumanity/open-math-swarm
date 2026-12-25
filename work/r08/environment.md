# Machine for slice r08

- 4 CPUs, 15 GB memory, no swap, 60 GB free disk before setup (49 GB after)
- `cloud/setup.sh`: 3 minutes (18:09:38 to 18:12:38 UTC), using prebuilt files; the Lean toolchain came from GitHub
- Checker test (`checker/run_tests.py`): all 9 cases as expected, 2 min 17 s while the agents were running
- Workflow tool: available. The slice asks for 10 agents; 8 agents were running at once five minutes in
  (probably the tool's own limit on a 4-CPU machine; load average was about 5, memory was not a limit)
- Pushing to `cloud/r08` works
