# Machine used for r12

- 4 CPUs, 15 GB memory, no swap, about 48 GB disk free after setup.
- `cloud/setup.sh` took about 3 minutes (18:10:45 to 18:13:54 UTC). Prebuilt Mathlib came from this repository's release, because cache.mathlib.org is blocked.
- Blocked hosts seen: cache.mathlib.org, data.palomar-registry.org, zenodo.org, api.semanticscholar.org. Literature checks therefore did not cover them.
- The Workflow tool is available. `cloud/papers.js` was started with three routes for each of nine conjectures and `agents` = 10.
- Pushing to `cloud/r12` works.
- Eight agents really run at once: the script asks for 10, the Workflow tool on 4 CPUs starts 8. CPU was not the limit at the start (load about 1).
- Checker self-test: all 9 cases as expected (5 min 42 s, with the agents running beside it).
