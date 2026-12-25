# Environment of session p11

- Machine: Linux, 4 CPUs, 16 GB memory, no swap, 48 GB of disk free after setup.
- Setup: about 3 minutes (Lean 4.36.0 from GitHub, Mathlib's prebuilt files from this repository's release).
- Blocked hosts seen so far: cache.mathlib.org, reservoir.lean-lang.org, zenodo.org, api.semanticscholar.org, data.palomar-registry.org.
- Workflow tool: available. The script starts at most 8 agents at once; 8 scouts started together.
- Checker test: all 9 cases as expected (4 min 23 s while 8 scouts were running; the checker runs 3 cases at once).
- Pushing to the branch `cloud/p11` works.
- Added for all agents: numpy, scipy, networkx, sympy, python-sat, ortools (pip).
- No changes to the scripts of this repository.
