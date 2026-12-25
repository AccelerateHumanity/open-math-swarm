# Referee report (literature lens): Green82.green_82

Verdict: not refuted. The elementary partial result holds. The write-up's status section needs an amendment (below).

## Prior work the claim could not open, now read
`lefttosolve2/open-math-agents` has `proofs/Green82.green_82.lean` on its main branch (commit 1e1d0aaa, 4854 lines).
I read its header, the final algorithm definitions, `termination`, `attained`, `exact_value` and `OMA.solution`,
not the whole proof. By the PR text (search API), it was salvaged from PR 266605 through PR 283411.

- It claims `answerAt n = minZeros n` for every n, where `answerAt` is the output of a two-sided search over
  stages s: lower certificates by `lowerCheck`, upper by a box search. Termination is proved without an a priori bound.
- So it claims an effective procedure (computability of minZeros), not a closed form. The header says it gives
  "no sharp asymptotic" and does not implement the decision procedures; the Lean definitions are noncomputable
  and the decidability of each stage is argued only in prose.
- A text search finds no `sorry`, `axiom` or `native_decide`. I did not compile it or check the proof.
- Its header mentions earlier desk notes by "@Ico-NLE" with "small examples". Not found, not read: the small
  values may overlap them.

Amendment needed: "the target is not settled" should read "no explicit formula or order of growth is known to us; a Lean
file accepted in open-math-agents claims an algorithmic exact answer for all n". "Proof, outcome pending" is out of date.

## Published literature
- Bedert, arXiv:2407.16075v2 (read: abstract, introduction): Theorem 1.4, Z(N) >= (log log N)^(1-o(1)); as claimed.
  Theorem 1.3 allows any finite integer coefficient set, so it covers A in Z (coefficients 0, 1, 2).
- Juskevicius-Sahasrabudhe, arXiv:2005.01695v3 (read: abstract, Theorem 1.1): O((n log n)^(2/3)); as claimed.
- Sahasrabudhe, arXiv:1610.07680 (one passage read): its example with exactly 2 zeros is a sine polynomial, not relevant here.
- MathWorld (search extract only): order of growth remains open.
- formal-conjectures PR 5067 (diff header read): statement of the problem; the merged statement came from PR 1897.
- No source reached gives a table of small values. No contradiction: the lower bounds are asymptotic only.

## Mathematics
- Lower bound re-derived: averaging over odd multiples of pi/2^K gives c_0 - S, S >= 1. Correct, including pairs a, -a.
- Upper bound: all 13 sets recounted with my own script (`work/q02/scratch/verify/g82lit.py`, exact Sturm counts):
  cardinalities 1..13, zeros 0, 1, then 2 for n = 3..13. Matches.

## Not opened
Palomar registry, Zenodo, Semantic Scholar, MathWorld itself, published journal versions; further GitHub searches were
rate-limited. Beyond the file above, the sources I could reach show no earlier statement of these small values.
