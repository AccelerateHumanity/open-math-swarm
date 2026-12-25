# Machine for r01

- 4 CPUs, 15 GB memory, 49 GB free disk after setup.
- Setup took 3 minutes (prebuilt Mathlib files; Lean came from GitHub).
- Blocked hosts seen so far: data.palomar-registry.org, zenodo.org, reservoir.lean-lang.org.
- The Workflow tool is available. The slice asks for 10 agents at once.
- Pushing to cloud/r01 works.
- Checker test: all 9 cases as expected. It took 10 minutes because the agents were computing at the same time.
  Run by hand, it needs `$HOME/.elan/bin` in PATH; `cloud/leancheck.py` adds that itself.
- After 15 minutes: 8 agents run at once although the slice asks for 10. The likely reason is a cap in the Workflow tool.
  The 4 CPUs are the bottleneck (load average 13); memory is not (13 GB available).
