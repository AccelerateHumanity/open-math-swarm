# Machine for slice q06

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start (49 GB after setup).
- Workflow tool: available; its cap here is 8 agents at once per workflow.
- Setup: 179 seconds in total, with the prebuilt files from this repository's `lab` release.
- Blocked for direct access: `cache.mathlib.org`, `zenodo.org`, `data.palomar-registry.org` seen so far (proxy answers 403).
- GitHub search: the hourly limit, shared with the other sessions, was used up when this slice started. Until it is
  free again `prior.py` answers "no answer" for GitHub; that is not a search result.
- A clone of the current Formal Conjectures main branch, with the pull requests named in the slice, was added by hand
  (the prompts refer to it; `setup.sh` does not make it).

## Changes to the kit made here (local copy only, not on this branch)

- Checker tests: all 9 cases as expected (68 seconds, two groups at once). With three groups at once the machine ran
  out of memory and two good cases failed for that reason; a full check can need 8 GB. So `leancheck.py` now runs one
  full check at a time (two quick probes besides), and `run.py` two computations at a time instead of three.
- GitHub search: 30 requests a minute are shared by all sessions of the account and were used up most of the time.
  `prior.py` now says NOT SEARCHED at once instead of retrying, and a slow background job fills its cache.
- New local index: all 8,451 Formal Conjectures pull request heads fetched with git (commits only, 50 MB, under a
  minute), their commit messages in one text file; `prior.py --name` searches it by problem number, without any API.
- `swarm.js`: two sentences about both of these in the paragraph on this machine's limits.

## After ten minutes

- Eight agents really run at once: the Workflow tool's cap for this machine. Memory (about 1 GB in use) and the CPUs
  (load about 4 on 4 CPUs) are not the limit in this slice.

## Outcome

- The workflow ran 51 agents in 53 minutes (from 07:52 to 08:45 UTC), none failed; every problem file has a result
  in `items/`. Peak load about 5 on 4 CPUs; memory was never short after the checker change above.
