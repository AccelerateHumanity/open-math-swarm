# Machine for session p17

- 4 CPUs, 15 GB memory, 49 GB of disk free after setup.
- Setup took about 3 minutes, with the prebuilt Mathlib files taken from this repository's release.
- Blocked hosts seen so far: cache.mathlib.org, reservoir.lean-lang.org, api.semanticscholar.org, zenodo.org,
  data.palomar-registry.org. Papers are read from arXiv's bulk copy on Google Cloud Storage.
- The Workflow tool is available. cloud/papers.js runs unchanged, with a limit of 8 agents at once.
- Checker tests: all 9 cases as expected, 3 min 9 s with the scouts running beside them.
