# Machine for slice q05

- 4 CPUs, 15 GB memory, no swap, about 49 GB of disk free after setup.
- Workflow tool: available.
- Setup: `cloud/setup.sh` took a little over 3 minutes (07:34 to 07:38 UTC). Lean 4.36.0 came from GitHub. Mathlib's prebuilt
  files came from this repository's release `lab`, because `cache.mathlib.org` is blocked.
- Blocked hosts seen so far: `cache.mathlib.org`, `reservoir.lean-lang.org`, `zenodo.org`, `data.palomar-registry.org` (proxy answers 403).
- GitHub: REST search was rate-limited at the start (30 searches a minute, shared). GraphQL search works.
- A clone of the current formal-conjectures main is in the lab folder as `fc-main`, with the branches pr/6596, pr/6598 and pr/6603.
