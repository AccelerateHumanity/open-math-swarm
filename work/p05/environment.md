# Environment of session p05

- 4 CPUs (Intel Xeon, 2.1 GHz), 15 GB memory, no swap, about 47 GB disk free after setup
- Setup: `cloud/setup.sh` took 2 min 25 s. The Lean toolchain came from GitHub releases, and Mathlib's prebuilt files from this repository's release, because `cache.mathlib.org` is blocked.
- Checker tests: all 9 cases came out as expected (6 min 50 s, while eight scouts were computing on the same machine)
- Blocked hosts (the proxy answers 403): arxiv.org, cache.mathlib.org, releases.lean-lang.org, oeis.org, mathoverflow.net, zenodo.org, api.semanticscholar.org, closedmath.com, data.palomar-registry.org
- Reachable: github.com, storage.googleapis.com (arXiv bulk copy), pypi.org, WebSearch extracts
- Workflow tool: available. Pushes to `cloud/p05`: accepted.
- Agents at once: 8 started immediately. The limit is the scheduler in `cloud/papers.js` (8 on a 4-CPU machine); the script was used unchanged.
- Memory: at 08:16 UTC a single Lean probe grew past 12 GB and the kernel killed it. The local copy of `cloud/leancheck.py` now runs probes (`--probe` only) with `lean -M 8000`. The full check that decides PASS or FAIL is unchanged.
- The run was stopped on request at about 09:14 UTC with two agents still working: the attack on 2610.23785 (Conjecture 6.6) and the second attempt on 2609.13764 (Conjecture 7.4).
