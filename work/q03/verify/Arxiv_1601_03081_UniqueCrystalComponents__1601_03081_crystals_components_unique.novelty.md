# Literature referee: Arxiv.«1601.03081».crystals_components_unique (partial claim)

Verdict: not refuted. The claim says "not proved": the formal statement is faithful, the problem is classified by a recurrence chain, and computation finds no counterexample up to 10^36. Nothing I could reach contradicts this.

## What I checked
- **Lean statement.** I read /root/lab/fc/.../UniqueCrystalComponents.lean.
  - The definition matches Definition 5 of the paper. The target matches the conjecture in the paper's conclusion: if n = ab is a crystal, no other couple c, d > 1 has n = cd and B(c,d) in N.
  - In fc-main the target is still tagged `research open`. The last commit touching it is #7051, which adds API lemmas.
- **The paper.** I read the full text via cloud/paper.py: /root/lab/papers/1601.03081v1.txt.
  - Theorem 4 says the solutions of (x+y-1)^2 = wxy are consecutive terms of a recurrence. The paper cites [1] for this.
  - Theorem 5 says crystals are exactly θ(a_n)θ(a_{n-1}). This matches the claimant's classification n(k,m) = (2u_m-1)(2u_{m+1}-1).
  - The conclusion states uniqueness only as a conjecture of the authors.
- **Related paper.** WebSearch extracts only, not read: Barbero–Cerruti–Murru, "Polynomial sequences on quadratic curves", arXiv:1512.03182. It has the same classification of (x+y-1)^2 = wxy, and says nothing about the uniqueness conjecture.
- **Web searches.** I ran six queries on crystals, the biharmonic mean, the Vieta condition, OEIS A210494, and 2025/2026 resolutions. None found a published proof or counterexample. The DeepMind formal-conjectures page lists it as open.
- **Prior-work tracker** (cloud/prior.py --arxiv 1601.03081). It lists 17 issues and PRs:
  - formal-conjectures PR #10585 (open) gives variants only.
  - lefttosolve2/open-math-agents has many sub-goal PRs (`R*.H*` names).
  - umaia1234/agentic-conjectures PR #71 is titled "Lean classification and partial cases". The claimant did not mention it.
  - I saw titles only; none claims the full statement.
- **Independent check.** I wrote work/q03/scratch/verify/crys_small.py, a brute force from the definition for n ≤ 4·10^5. It finds 70 crystals. The set equals the chain set exactly, and no n has two decompositions. This agrees with the claimed classification.

## Sources I could not open
- arXiv/Zenodo/Palomar/Semantic Scholar pages directly. The citing-papers search was blocked.
- The bodies of umaia1234 PR #71 and lefttosolve2 PRs. Access was 403 / rate-limited, so I saw titles only.

The sources I could reach show no earlier resolution. A resolution in an unreachable source cannot be excluded.

## Minor note
The write-up omits umaia1234/agentic-conjectures PR #71 from its prior-work list. Its title says partial cases only, so this does not affect the claim.
