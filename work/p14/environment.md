# Environment of session p14

- Machine: 4 CPUs (x86_64, 2.1 GHz), 16 GB memory, no swap, 48 GB disk free after setup.
- Setup: 3.5 minutes with `cloud/setup.sh`. Lean 4.36.0 came from GitHub, Mathlib's prebuilt files from this repository's `lab` release.
- Checker tests: all 9 cases as expected (3 min 54 s, run while the scouts were working).
- Blocked hosts seen so far: cache.mathlib.org, zenodo.org, data.palomar-registry.org, api.semanticscholar.org.
- Reachable: github.com, storage.googleapis.com (arXiv's bulk copy), web search (extracts only).
- Workflow tool: available. 7 scouts started at once; the script allows 8 agents at a time.
- Pushing to `cloud/p14`: works.
- Changes to the kit: none.

## State at the end

The run was stopped early, on request, to save usage. Files in folders without a `result.json` are unfinished notes.
- Not finished: 2506.19758 second question, 2504.11941 Conjecture 6.2, 2507.03972 Problem 4, 2505.02564 open question; second attempt on 2503.09121 Conjecture 1.10 (first result: partial).
- Accepted in Lean, reviews incomplete: 2506.20556 (no review), 2511.17374 (proof review missing).
- 2507.15006 Conjecture 4.4: the proof reviewer found a wrong list of genera in the write-up; corrected afterwards. The Lean disproof was not affected.
- Not attempted: candidates that the scouts rated below 4 in tractability (listed in `scout/`).
- Agents at once: 8. Two agents were cut off once by a usage limit and were run again.
