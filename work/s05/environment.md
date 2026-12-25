# Environment for s05

- 4 CPUs, 15 GB memory, no swap, 48 GB free disk after setup.
- Setup took a little over 3 minutes (18:15:40 to 18:18:52 UTC), with Mathlib's prebuilt files.
- Blocked hosts seen so far: data.palomar-registry.org, zenodo.org, api.semanticscholar.org.
- The Workflow tool is available; the script is started with a limit of 10 agents at once.
- Pushes go to the branch cloud/s05.
- Checker test: all 9 cases as expected.
- Agents at once: the 6 scouts run together (one per batch, so the number of batches is the limit at first); the script's own limit is 10.
