# Machine for s03

- 4 CPUs, 15 GB of memory, 48 GB of free disk after setup, Linux.
- `cloud/setup.sh`: just under 3 minutes with the prebuilt files published as a release of this repository.
- Blocked hosts seen so far: cache.mathlib.org (the release copy is used instead), zenodo.org, api.semanticscholar.org, data.palomar-registry.org. arXiv papers come from the public bulk copy through `cloud/paper.py`.
- The Workflow tool is available and runs `cloud/papers.js` unchanged. Pushing to `cloud/s03` works.
- Checker test (`checker/run_tests.py`): every case as expected.
- After half an hour: 8 agents really run at once although the script asks for 10. The limit is the Workflow tool on a 4-CPU machine, not memory (about 15 GB available) or load (4 to 6).
