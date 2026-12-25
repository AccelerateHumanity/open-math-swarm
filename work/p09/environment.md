# Environment of session p09

- 4 CPUs, 15 GB of memory, no swap assumed; 60 GB of disk free at the start, 48 GB after setup
- `cloud/setup.sh`: 173 seconds, using this repository's release copy of Mathlib's prebuilt files (Lean 4.36.0)
- Checker tests: all 9 cases as expected, 3 minutes while eight agents were running
- Blocked hosts (proxy answers 403): arxiv.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org,
  data.palomar-registry.org, cache.mathlib.org, release.lean-lang.org
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org
- Workflow tool available; 8 agents run at once (the script's own limit; all 8 scouts started immediately)
- Pushing to `cloud/p09` works
- No changes to the scripts were needed so far
