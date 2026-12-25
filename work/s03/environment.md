# Machine for s03

- 4 CPUs, 15 GB of memory, 48 GB of free disk after setup, Linux.
- `cloud/setup.sh`: just under 3 minutes with the prebuilt files published as a release of this repository.
- Blocked hosts seen so far: cache.mathlib.org (the release copy is used instead), zenodo.org, api.semanticscholar.org, data.palomar-registry.org. arXiv papers come from the public bulk copy through `cloud/paper.py`.
- The Workflow tool is available and runs `cloud/papers.js` unchanged. Pushing to `cloud/s03` works.
- Checker test (`checker/run_tests.py`): every case as expected.
