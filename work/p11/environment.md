# Environment of session p11

- Machine: Linux, 4 CPUs, 16 GB memory, no swap, 48 GB of disk free after setup.
- Setup: about 3 minutes (Lean 4.36.0 from GitHub, Mathlib's prebuilt files from this repository's release).
- Blocked hosts seen so far: cache.mathlib.org, reservoir.lean-lang.org, zenodo.org, api.semanticscholar.org, data.palomar-registry.org.
- Workflow tool: available. The script starts at most 8 agents at once; 8 scouts started together.
- Checker test: all 9 cases as expected (4 min 23 s while 8 scouts were running; the checker runs 3 cases at once).
- Pushing to the branch `cloud/p11` works.
- Added for all agents: numpy, scipy, networkx, sympy, python-sat, ortools (pip).
- No changes to the scripts of this repository.
- At most 8 agents ran at once (the script's limit). One agent failed on the account's limit for concurrent requests and was restarted by the script.
- GitHub's issue search was often rate-limited, so the searches for earlier solutions are incomplete.
- The run was stopped early on request, to save usage. Unfinished: 2508.04209 Conjecture 7.1, 2509.01428 Section 4 conjecture, 2511.08665 Conjecture 2.4.11 (no result); 2506.23355 Question 6.6 (Lean accepted, no result.json, not reviewed); 2509.07434 Question I (Lean accepted, not reviewed).
