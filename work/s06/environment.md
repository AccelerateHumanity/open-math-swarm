# Machine for slice s06

- 4 CPUs, 15 GB memory, no swap, 59G disk free at the start
- Workflow tool: available; workflow script cloud/papers.js, 10 agents allowed at once
- Papers: cloud/paper.py works (arXiv bulk copy)
- Pushing: works, branch cloud/s06
- Setup took about 3.5 minutes (18:16 to 18:20 UTC), with the prebuilt files from this repository's release
- Checker tests: all 9 cases as expected, 2 minutes (three cases at once)
- Blocked hosts seen so far: cache.mathlib.org, zenodo.org, api.semanticscholar.org, data.palomar-registry.org
- After about 12 minutes: 6 agents running at once (5 scouts, 1 attack), load 3.3. The limit so far is the number of tasks available, not the cap of 10 or the machine
