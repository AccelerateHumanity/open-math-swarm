# Environment

- CPUs: 4; memory: 15 GB; free disk: 49G
- Setup time: about 3 minutes (18:09:43 to 18:12:41 UTC), with prebuilt Mathlib files
- Blocked hosts seen so far: cache.mathlib.org (the copy in this repository's release was used instead), data.palomar-registry.org, zenodo.org (HTTP 403 from the proxy)
- Workflow tool: available; cloud/papers.js started with agents = 10
- Push to cloud/r09: works
- Checker test: all 9 cases as expected (1 min 46 s)
- Agents at once: 8 (measured after ten minutes), although the script asks for 10. The likely limit is the Workflow tool's own cap, since memory is mostly free.
