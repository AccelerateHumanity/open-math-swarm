# Machine for slice r07

- 4 CPUs, 15 GB of memory, 60 GB of disk free before setup, 47 GB after it.
- `cloud/setup.sh`: 3 minutes (18:10:37 to 18:13:40 UTC), prebuilt Mathlib files used, no source build.
- Checker self-test: all 9 cases as expected. `lake` has to be on the PATH (`$HOME/.elan/bin`); the first call without it failed.
- Blocked hosts seen so far: data.palomar-registry.org, zenodo.org, api.semanticscholar.org, reservoir.lean-lang.org.
- Workflow tool: available. `args` asked for 10 agents at once; 8 were running after eleven minutes, load about 8 on 4 CPUs,
  so the limit appears to be the Workflow tool's own cap for this machine, not memory (13 GB still available).
- Pushes go to `cloud/r07`.
