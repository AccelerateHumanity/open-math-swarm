# Machine

- 4 CPUs, 15 GB memory, 60 GB free disk at the start (49 GB after setup).
- `cloud/setup.sh` took 3 minutes (18:10:57 to 18:13:53 UTC): Lean 4.36.0 from GitHub, Mathlib's prebuilt files decompressed, helper library built.
- Blocked hosts seen so far: zenodo.org, data.palomar-registry.org (HTTP 403 from the network settings).
- The Workflow tool is available; `cloud/papers.js` was started unchanged with the ten conjectures of `cloud/run/r11.json`.
- Pushing to `cloud/r11` works.
- Checker tests: all 9 cases as expected (6 minutes, while the agents were already running).
- After ten minutes: 8 agents running at once, though the script allows 10. The likely limit is the Workflow tool's own cap on a 4-CPU machine. Load average about 8, 12 GB memory available.
