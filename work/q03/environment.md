# Machine for slice q03

- 4 CPUs, 15 GB memory, about 49 GB free disk after setup.
- Setup: about 3 minutes with the prebuilt files published as a release of this repository.
- Workflow tool: available.
- Blocked hosts: arxiv.org, oeis.org, erdosproblems.com, zenodo.org, data.palomar-registry.org,
  api.semanticscholar.org, cache.mathlib.org, reservoir.lean-lang.org. Reachable: api.github.com, storage.googleapis.com.
- GitHub GraphQL is refused, so cloud/prior.py uses REST search (30 requests a minute, shared with other sessions).
  Local change to cloud/prior.py: skip GraphQL, 6.5 s between requests, up to 6 tries with longer waits when rate limited.
- cloud/setup.sh does not create lab/fc-main, which the prompts mention; it was cloned by hand, with the pull requests
  named in the slice as branches pr/NUMBER.
- Checker tests: all 9 cases as expected (with ~/.elan/bin on PATH).
- Concurrency after 10 minutes: 8 agents at once (the cap of swarm.js and of the Workflow tool); load average about 3 on 4 CPUs, memory not limiting.
- Run stopped early at the owner's request (relayed by another session) after about 1 h 50 min, with 37 of 40 problem files triaged.
