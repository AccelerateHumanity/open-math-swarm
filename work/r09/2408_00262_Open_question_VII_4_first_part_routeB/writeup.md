# arXiv:2408.00262, Open question VII.4 (first part), route B

**Statement.** Does the diamond-free fragment of CK+N+I coincide with that of CK+N+I+C (= IK)?

**Verdict: already solved; the answer is NO.** A. Das, J. de Groot, I. Shillito, "Diamond-free parts of
intuitionistic modal logics", The Proof Theory Blog, 3 October 2025,
https://prooftheory.blog/2025/10/03/diamond-free-parts-of-intuitionistic-modal-logics/ .
The page was not opened; only search extracts were seen. They report its Theorem 3 as: IK^N = CK+{3,5} has
diamond-free part strictly between those of CK and IK (3 = N, 4 = C, 5 = I). The survey arXiv:2608.29708
(Problem 6.29) still lists the question as open.

**What route B did.** No new mathematics. Route A (folder ending in routeA) has a separating formula,
F = ((B -> E) -> B) -> B with B = box(p or not p), E = (not box not p) or (not box not not p),
a derivation in IK and a 7-world countermodel. That argument was read through here, `verify.py` was rerun
(frame conditions, axioms over all upsets, failure of F), and `draft.lean` was compiled with `--probe`: exit 0.
The credit for the answer belongs to the blog post. Whether its formula is the same as F is not known here.

**Correction to the brief.** The question is not open: the brief's status check missed the blog post.

**Not checked.** The blog page itself; Zenodo, Palomar, Semantic Scholar (blocked); GitHub issue search by arXiv
number (rate limited). The second part of VII.4 (finite axiomatisability) was not worked on.
