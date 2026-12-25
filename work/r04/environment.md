# Machine for slice r04

- 4 CPUs, 15 GB memory, 49 GB free disk after setup.
- `cloud/setup.sh` took about 3 minutes with Mathlib's prebuilt files.
- Blocked hosts seen: reservoir.lean-lang.org, data.palomar-registry.org, zenodo.org, api.semanticscholar.org.
- The Workflow tool is available. It runs at most 8 agents at once (tool limit; the slice asks for 10).
- `cloud/papers.js` was run from a copy with the content of `cloud/run/r04.json` written into it as the
  arguments. Nothing else in the script was changed.
- Checker self-test: all 9 cases as expected (`$HOME/.elan/bin` must be on PATH when running it by hand).
