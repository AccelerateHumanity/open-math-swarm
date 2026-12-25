# Environment for s07

- 4 CPUs, 15 GB memory, 48 GB disk free after setup.
- Setup took about 3 minutes. cache.mathlib.org is blocked, so the copy in the `lab` release was used.
- Blocked hosts seen: data.palomar-registry.org, zenodo.org, api.semanticscholar.org.
- Workflow tool available; pushes to `cloud/s07` are accepted.
- Checker test: all nine cases as expected (2 min 44 s, with the scouts running at the same time).
- Agents at once: the script allows 10; 9 were active 24 minutes after the start, before all scouts had finished. Load about 3 on 4 CPUs, 1 GB memory in use: the limit is the script's setting, not the machine.
