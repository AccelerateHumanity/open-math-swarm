# Machine for slice q06

- 4 CPUs, 15 GB memory, no swap, about 60 GB of disk writable at the start (49 GB after setup).
- Workflow tool: available; its cap here is 8 agents at once per workflow.
- Setup: 179 seconds in total, with the prebuilt files from this repository's `lab` release.
- Blocked for direct access: `cache.mathlib.org`, `zenodo.org`, `data.palomar-registry.org` seen so far (proxy answers 403).
- GitHub search: the hourly limit, shared with the other sessions, was used up when this slice started. Until it is
  free again `prior.py` answers "no answer" for GitHub; that is not a search result.
- A clone of the current Formal Conjectures main branch, with the pull requests named in the slice, was added by hand
  (the prompts refer to it; `setup.sh` does not make it).
