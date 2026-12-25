# Arxiv.«2106.03214».StabilizerRank.superpolynomial_stabilizer_rank

## Formal statement
∀ d C : ℕ, ∃ N, ∀ n ≥ N, ∀ r, HasStabilizerDecomposition r (magicState n) → C * n^d < r.

Here magicState n x = exp(iπ/4)^{|x|} is (√2)^n · |T⟩^{⊗n}. A stabilizer function is
1_{t+U}(x) · i^{(l·x mod 2)} · (-1)^{q(x)}. Up to a nonzero scalar, these are exactly the n-qubit
stabilizer states (Dehaene–De Moor / Van den Nest normal form). Restricting the ambient
linear and quadratic forms to t+U gives every affine-plus-quadratic phase on t+U. The
cross term from i^{a+b mod 2} vs i^a i^b is (-1)^{ab}, which is quadratic and is absorbed by q.
So the least r with HasStabilizerDecomposition r (magicState n) is the exact stabilizer rank
χ(|T⟩^{⊗n}). The statement says χ(|T⟩^{⊗n}) grows faster than every polynomial. I found no
formalization flaw: the edge cases (n = 0, C = 0, r = 0) do not matter for an eventual statement.

## Literature
- Yinchen Liu and Huanyi Zhou, "Exponential lower bounds on exact stabilizer rank of magic
  states", arXiv:2612.02236v1 (1 Dec 2026). I read the full text through the bulk copy.
  Their Theorem 1 says: under Theorem A (OpenAI, "Euclidean geometry in the asymptotic spectrum
  of tensors", OpenAI Math Release preprint, 24 Nov 2026, Thm 1.1(1),(2)), χ(|T⟩^{⊗n}) ≥ 2^{n/384}
  for all n ≥ 1. Appendix A gives 2^{0.0656 n} for any product of non-stabilizer states,
  using further unrefereed 2026 preprints (Li 2026 arXiv:2611.04175 and Vassilevska Williams 2026).
- The same paper cites concurrent work by Jack Ryan (preprint, Nov 2026, manuscript) that
  reportedly formalizes in Lean 4 the implication from Theorem A to an exponential bound. I could
  not find or read it.
- Since 2^{n/384} eventually exceeds C·n^d, this settles the formal statement, conditional on
  OpenAI's Theorem A.

## What I checked
- The reduction (2) is χ(ψ) ≥ 2^{-(a+b+c)/3} φ(ψ) for spectral points with φ(EPR) ≤ 2^{2/3}.
  It uses the Bravyi–Fattal–Gottesman tripartite normal form and the spectral-point axioms.
  It is short and classical, and I checked it.
- Claim 1 arithmetic: the parallelogram A, B, A', B' with C at its centre has sides 1 and √3 and
  diagonals 2, so W = 1+√3. For k = 16 the bound (1 + W log2(1 - 2^{-2k(2-√3)/W}))/3 ≈ 0.1748 > 1/6,
  and t = 4k = 64. I recomputed this.
- I read the statement of Theorem 1.1 in the OpenAI preprint (intro.tex in github.com/openai/math,
  preprints/Euclidean-geometry-...-November-24-2026). It gives a binary wire price ‖u-v‖, a
  shared-label price W(S) log2 q with W the normalized mean width (half-perimeter in the plane),
  and spectral points F_S with compatibility. This matches the "Theorem A" that Liu–Zhou use.

## Uncertainty
The OpenAI preprint (86 pages, AI-generated) and the Liu–Zhou preprint are not peer reviewed,
and I did not check the proof of Theorem A. The T-gate injection and Toffoli preparation step
(Jones 2013) is standard. Main risk: an error in Theorem A.

Sources I could not open: arxiv.org pages directly, Zenodo, Semantic Scholar, the Ryan
manuscript, and GitHub issues (API rate limit). Issue 8163 was closed by PR #8164, which added
this formalization; it is not a resolution.
