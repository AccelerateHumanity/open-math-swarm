# Environment for t01

- CPUs: 4
- Memory: 15 GB, no swap
- Free disk at start: 59G
- Workflow tool: available, cloud/team.js started with 8 agents
- Setup: about 3 minutes with the prebuilt files. elan could not fetch the toolchain from its usual host; setup took it from GitHub releases.
- cache.mathlib.org is blocked; the Mathlib files came from this repository's release copy.
- Checker tests: all 9 cases as expected. At most two Lean slots at a time (memory limit in cloud/leancheck.py); up to 8 agents run at once.
