# Environment for r02

- 4 CPUs, 15 GB memory, no swap; 48 GB disk free after setup.
- Setup: 2 min 53 s, exit code 0. Lean 4.36.0 with Mathlib's prebuilt files.
- Checker test suite: all 9 cases as expected.
- Workflow tool: available. The slice asks for 10 agents at once; 8 were running six minutes after start.
- Pushes to `cloud/r02` work.
- Blocked hosts: `cache.mathlib.org` (setup used the copy in this repository's `lab` release). The Lean toolchain could not be fetched from its usual host and came from GitHub releases. Hosts blocked for literature searches are named in each result.
