# Machine for slice q07

- 4 CPUs, 15 GB memory, 60 GB free disk before setup (48 GB after)
- Setup: 175 seconds with the prebuilt files published in this repository's release (Mathlib's cache host is blocked)
- Blocked hosts seen: arxiv.org, www.erdosproblems.com, oeis.org, api.semanticscholar.org, zenodo.org, en.wikipedia.org, data.palomar-registry.org, reservoir.lean-lang.org
- Reachable: github.com, storage.googleapis.com
- GitHub's search API gave a secondary rate limit error at the start, so some lookups may be incomplete
- Workflow tool: available
- Checker: all 9 test cases as expected (157 s, run next to the agents)
- Agents at once: 8 (the script's limit). CPU load stayed below 3 throughout, so the scheduler is the limit and not the machine. The main run took 40 minutes for 55 agents
- GitHub: GraphQL is refused here and the REST search (30 requests a minute, shared by the whole account) was over its limit, so many issue searches in this slice did not run. `cloud/prior.py` was changed on this machine only: one search at a time, a shared pause after a refusal, and a clear NOT SEARCHED when it gives up
- Instead of the search: all 8,451 pull request heads of google-deepmind/formal-conjectures were fetched with git, and `prior.py --name` lists those that touch the problem file
