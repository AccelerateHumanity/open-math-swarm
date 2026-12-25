# Environment of session p14

- Machine: 4 CPUs (x86_64, 2.1 GHz), 16 GB memory, no swap, 48 GB disk free after setup.
- Setup: 3.5 minutes with `cloud/setup.sh`. Lean 4.36.0 came from GitHub, Mathlib's prebuilt files from this repository's `lab` release.
- Checker tests: all 9 cases as expected (3 min 54 s, run while the scouts were working).
- Blocked hosts seen so far: cache.mathlib.org, zenodo.org, data.palomar-registry.org, api.semanticscholar.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy), web search (extracts only).
- Workflow tool: available. 7 scouts started at once; the script allows 8 agents at a time.
- Pushing to `cloud/p14`: works.
- Changes to the kit: none.
