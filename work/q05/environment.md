# Machine for slice q05

- 4 CPUs, 15 GB memory, no swap, about 49 GB of disk free after setup.
- Workflow tool: available.
- Setup: `cloud/setup.sh` took a little over 3 minutes (07:34 to 07:38 UTC). Lean 4.36.0 came from GitHub. Mathlib's prebuilt
  files came from this repository's release `lab`, because `cache.mathlib.org` is blocked.
- Blocked hosts seen so far: `cache.mathlib.org`, `reservoir.lean-lang.org`, `zenodo.org`, `data.palomar-registry.org` (proxy answers 403).
- GitHub: REST search was rate-limited at the start (30 searches a minute, shared). GraphQL search works.
- A clone of the current formal-conjectures main is in the lab folder as `fc-main`, with the branches pr/6596, pr/6598 and pr/6603.
- Checker tests: every case as expected, run 07:56 to 08:02 UTC while eight agents were working. A first run failed only
  because `lake` was not on the PATH of the shell (`export PATH=$HOME/.elan/bin:$PATH` fixes it; `leancheck.py` sets it itself).

## After ten minutes

- Eight agents run at once, which is the scheduler's cap in `cloud/swarm.js` (and the Workflow tool's cap per workflow).
  Memory is not the limit (about 1 GB in use of 15). The load average was 5 to 7 on 4 CPUs, from computations and Lean checks.
- Zenodo, the Palomar registry and Semantic Scholar are blocked (403), so `prior.py` reports them as NOT SEARCHED.

## Stopped early

- The run was stopped at about 09:08 UTC, at the project owner's request relayed by another session, to save usage.
  Problem files without a result were not completed for that reason.
