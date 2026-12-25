# Environment of session p13

- 4 CPUs, 15 GB memory, 48 GB free disk after setup.
- Setup: 171 seconds (Lean 4.36.0; Mathlib's prebuilt files from this repository's release copy).
- Blocked hosts seen: arxiv.org, oeis.org, cache.mathlib.org, zenodo.org, api.semanticscholar.org,
  data.palomar-registry.org. Reachable: GitHub, storage.googleapis.com (arXiv bulk copy), web search extracts.
- Workflow tool: available. Pushing to the branch cloud/p13 works.
- Checker tests: 9 of 9 cases as expected (2 min 54 s, run while the scouts were working).
  `lake` has to be on the PATH first: `export PATH="$HOME/.elan/bin:$PATH"`. Nothing in the kit was changed.
- Agents running at once: 8, the scheduler limit in cloud/papers.js (chosen for 4 CPUs); memory use stays low.
- Run stopped early at 09:04 UTC by request (usage limit). Open at that moment: Lean for 2501.12378 Conj. 20, second attacks on 2502.12712 Conj. 5.4 and 2502.21184 Conj. 2.42, first attack on 2512.24221 Conj. 1.
