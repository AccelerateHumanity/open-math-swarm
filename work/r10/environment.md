# Machine notes, session r10

- 4 CPUs, 15 GB memory, 48 GB disk free after setup.
- Setup took about 3 minutes; Mathlib's prebuilt files came without trouble. No download was blocked during setup.
- Blocked hosts seen by the agents' lookups: zenodo.org, data.palomar-registry.org, api.semanticscholar.org.
- Checker self-test: every case as expected (2 min 8 s). It needs `$HOME/.elan/bin` on the PATH; `cloud/leancheck.py` sets that itself.
- The Workflow tool is available.
- Eight agents really run at once, although the script allows ten: the Workflow tool itself starts no more. CPU load was about 1 of 4 after ten minutes, so the processors are not the limit.
