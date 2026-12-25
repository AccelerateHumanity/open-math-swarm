# Referee report, lens LITERATURE: bergman_toeplitz_zero_product_problem

Verdict: not refuted (partial claim). The target statement stays open.

## Literature (WebSearch extracts only; no paper was opened)
- General disc problem described as open in the extracts of arXiv 2610.26139 ("Even in the case B_1 = D ... remains unknown"),
  arXiv 2609.20555 and Wang, J. Funct. Spaces 2025 (jofs/4435105). No extract showed a later proof or counterexample.
- Known cases, none containing or contradicting the claim: Ahern-Cuckovic 2001 (harmonic; one radial symbol);
  Le 0712.0167 (all but possibly one radial); Qin-Liu-Huang 2612.14363 (an extract confirms that Theorem 1.1 concerns
  products of two operators, one symbol having a finite angular Fourier expansion; its exact statement was not seen);
  2610.26139 (harmonic, unit ball); 2610.30209 (harmonic symbols, Fock space).
- Relevant work the write-up omits or underdescribes:
  - Das-Narayanan, NYJM 31 (2025) 984-1001, arXiv 2504.04270: annulus, Hardy and Bergman, no zero divisors under a
    condition on the Fourier expansions of the symbols. Nearest in type; a different domain. Exact hypotheses not seen.
  - Alshormani-Guediri, Brown-Halmos type theorems on the upper half-plane (symbols depending on y).
  - 2609.20555 reports NONZERO zero products on the Fock space (bounded symbols for a parameter range, on polynomials).
    This does not contradict the claim: other space, no half-line of frequencies with an edge, which step 3 uses.
  - 2412.12551: periodic symbols on periodic planar domains (spectra, not zero products).
- No extract showed the periodic half-plane statement. That does not establish novelty.
- PR 11412: the clone diff adds one file of 129 lines, as claimed. No other GitHub issue or PR found by statement name.

## Consistency check of the proof (by hand, secondary to this lens)
Matrix entries, region Re(theta) > -min(i,k)/2, the shift theta -> theta+1 with indices i-1,k-1, isolation of the j=0
term, and the real-valued corollary all check out. No numerics or Lean.

## Not searched or not opened
arxiv.org, Zenodo, Palomar registry, Semantic Scholar, MathOverflow; GitHub search for "Toeplitz" failed (rate limit).
The full text of Louhichi-Rao-Yousef 2009 was not found, so its results were not compared.
