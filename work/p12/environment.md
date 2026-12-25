# Machine for session p12

- 4 CPUs, 15 GB memory, no swap, about 48 GB free disk after setup; Linux.
- Setup took a little over three minutes (07:35:46 to 07:38:57 UTC), with Mathlib's prebuilt files from this
  repository's release because `cache.mathlib.org` is blocked. Lean 4.36.0 came from GitHub.
- Blocked hosts seen so far: cache.mathlib.org, arxiv.org, oeis.org, zenodo.org, api.semanticscholar.org,
  data.palomar-registry.org. Papers are read from arXiv's bulk copy on Google Cloud Storage.
- The Workflow tool is available. `cloud/papers.js` runs at most 8 agents at once.
- Pushing to the branch `cloud/p12` works.
- Checker tests: all nine cases as expected (five minutes while eight agents were working). `lake` must be on the
  PATH first: `export PATH=$HOME/.elan/bin:$PATH`.
- Change on this machine only: quick Lean probes (`cloud/leancheck.py --probe`) get a memory limit of 7 GB
  (`lean -M 7000`), because one probe reached 10 GB. The checker that gives verdicts is unchanged.

## End of the run

Stopped early at 09:07 UTC on request (a peer session relayed that the owner wanted the run wrapped up),
with four chosen conjectures still open and two proof reviews unfinished. Everything written so far is
pushed to `cloud/p12`. About 8 agents ran at once; the limit was the 4 CPUs and 16 GB (Lean compilations).
