# Machine used for session p03

- 4 CPUs, 15 GB of memory, about 48 GB of disk free after setup.
- Setup took 3 min 54 s with this repository's copy of Mathlib's prebuilt files (Lean 4.36.0).
- Blocked hosts (proxy answers 403): arxiv.org, cache.mathlib.org, oeis.org, mathoverflow.net, zenodo.org,
  api.semanticscholar.org, data.palomar-registry.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy), pypi.org.
- Workflow tool: available. The script starts at most 8 agents at once, and all 8 scouts started together.
- Checker tests: all 9 cases as expected, 5 min 18 s on a cold file cache while 8 agents were running.
- Pushing to the branch cloud/p03 works.
- Measured over more than an hour: 8 agents really run at once. The limit is the script's own setting (LIMIT = 8); the
  machine keeps up (load 2 to 10 on 4 CPUs). Memory reached its tightest when a Lean job (7 to 9 GB resident,
  much of it shared file mappings) ran beside another; at least 10 GB stayed available.
- The container restarted once, 24 minutes in. The workflow resumed from its journal and finished work was kept;
  the agents that were running at that moment were continued.
- Changes to this session's copy: `cloud/leancheck.py --probe` now runs Lean with a memory limit of 10.5 GB (`-M 10500`, which includes about 6.6 GB of mapped Mathlib files; a first try with 5000 broke every probe for about a minute). One
  probe had grown past 11 GB and left the machine under 3 GB; it was stopped by hand. Full checks are unchanged.
- Flaw in `cloud/papers.js`: the second attempt on a conjecture is told to return `duplicate` when a results file
  exists, and the first attempt always leaves one. Affected second attempts are rerun from a corrected copy.
- The run was stopped early on request, after about 1 h 35 min, to save usage. Open items were not completed.
