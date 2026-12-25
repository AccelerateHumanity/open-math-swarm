# Machine for slice q08 (25 December 2026)

- 4 CPUs, 15 GB memory, no swap; about 49 GB disk free after setup.
- Setup took about four minutes in total. The first run of `cloud/setup.sh` stopped because the
  download of `mathlib-cache.tar.part00` was reset; fetching the parts again with resume
  (`curl -C -`) worked and both SHA-256 sums matched. The remaining setup steps were then run by hand.
- Blocked hosts seen: arxiv.org, cache.mathlib.org, reservoir.lean-lang.org, zenodo.org,
  data.palomar-registry.org. Not searched directly: arXiv listings, Zenodo, Palomar.
- GitHub GraphQL is refused here; `cloud/prior.py` falls back to the REST search, which is
  rate limited (secondary limits were hit).
- The Workflow tool is available and allows 8 agents at once.
- Checker tests: every case as expected.
