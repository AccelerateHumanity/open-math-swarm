# Environment of session p18

- Machine: 4 CPUs (x86_64), 16 GB memory, 48 GB disk free after setup.
- Setup: 4 min 9 s with `cloud/setup.sh`, using this repository's `lab` release for Mathlib's prebuilt files.
- Checker tests: all 9 cases as expected (2 min 31 s, run while the scouts were working).
- Blocked hosts seen so far: cache.mathlib.org, zenodo.org, data.palomar-registry.org, api.semanticscholar.org, reservoir.lean-lang.org.
- Workflow tool: available. 7 scouts started at once. After 10 minutes, and since then, 8 agents run at once: the limit is the script's own cap (8), not the machine. Load average stays at 2 to 5 on 4 CPUs, with about 10 GB of 16 GB free.
- Pushing to `cloud/p18`: works.
- Changes to the kit: none.
- GitHub search: the REST search quota (secondary rate limit) ran out after the first 15 minutes, since all agents of the session share it. `cloud/prior.py` and `gh api search/issues` then fail for a while, and several prior-art searches were cut short for that reason.
- Run stopped early at 09:06 UTC, at the request of another session that passed on a message from the project owner to save usage. At that point 15 of the 17 chosen conjectures had a result.
