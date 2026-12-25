# Machine and setup (s08)

- 4 CPUs, 15 GB memory, 48 GB disk free after setup.
- `cloud/setup.sh` finished without errors; Lean and Mathlib's prebuilt files are in place.
- Checker test: all nine cases as expected (about two minutes on this machine while scouts were running).
- Workflow tool: available; `cloud/papers.js` started with `agents: 10`.
- Hosts refused by the network rules so far: data.palomar-registry.org, zenodo.org, api.semanticscholar.org, reservoir.lean-lang.org.
- Pushes go to the branch `cloud/s08`.
- After 20 minutes: eight agents had been active in the last three minutes (limit set to 10). Fewer tasks than slots
  were ready then, because only three of five scouts had finished. Load about 3.5, memory not a bottleneck.
