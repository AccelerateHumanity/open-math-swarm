# Machine for session p02

- 4 CPUs, 15 GB memory, no swap, 60 GB of free disk at the start (49 GB after setup).
- Setup: 3 minutes 14 seconds (Lean 4.36.0 from GitHub, Mathlib's prebuilt files).
- Checker test (`checker/run_tests.py`): all 9 cases as expected, 2 minutes 55 seconds with agents running beside it.
- Hosts refused by the network rules: data.palomar-registry.org, zenodo.org, api.semanticscholar.org,
  reservoir.lean-lang.org. The kit's README also lists arxiv.org as out of reach (papers come from the bulk copy).
- Workflow tool: available. Agents at once: 8, the limit set in `cloud/papers.js` for 4 CPUs.
- After 45 minutes: 8 agents ran at once whenever enough tasks were ready. Load 2 to 7 on 4 CPUs and at most 5 GB of
  memory in use, so the machine is not the limit; the script's limit of 8 and slow scouts at the start are.
- Pushing to the branch `cloud/p02` works.
