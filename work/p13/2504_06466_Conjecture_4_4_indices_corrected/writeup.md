# arXiv:2504.06466, Conjecture 4.4 (indices repaired): already solved

**Source.** K. Barrese, J. Elder, P. E. Harris, A. Simpson, *Enumerating Flat Fubini Rankings*, arXiv:2504.06466v1, Section 4.1, equation (2), repeated in Section 6(3).

**Statement considered.** For all j >= 1, s(2j+1, j+1) = sum_{i=0}^{j} E2(j,i) 2^i, where s(n,k) counts Fubini rankings of length n with k maximal strictly increasing runs whose first entries strictly increase, and E2 is as in OEIS A340556 (descents of Stirling permutations, counting the final position).

**The indices were repaired.** The paper prints s(2j+1, j-1) = sum_{i=0}^{j-1} E2(2j+1,i) 2^i. That is false at j = 2 (s(5,1) = 1, right side 2). The paper's text (k as large as possible, n odd) and its Table 2 give the version above.

**Verdict: already solved, not by us.**

1. *Run polynomials of strictly flattened Fubini rankings*, manuscript without author byline, GitHub `xieboyan1/strictly-flattened-fubini-rankings`, commit 3ea72b8faa21200ed178b328ed83138dc21c9416, 26 November 2026, section "The extremal odd lengths". It states that OpenAI Codex was used to develop the arguments. We read this section and the results it uses. Its Lean files do not cover this corollary.
2. A Lean 4 proof of exactly the repaired statement, GitHub `lean4human/L4H-20261210-091227-00C4-BarreseElderHarrisSimpsonOddMaximalRuns`, pull request 2, merged 18 December 2026. We compared its `Target.lean` with the paper (definitions agree, ranks shifted to start at 0) and found no `sorry` or axiom in the text of `Solution.lean`. We did not compile it.

**Idea of the published proof.** Delete the initial unique minimum. Over an alphabet [m], the rest splits uniquely into blocks D_y followed by y, with y increasing and D_y a subset of {y,...,m} written in increasing order; each nonempty D_y adds one run. With 2j letters and j extra runs, every block has length two, so there are e_j(1,...,m) = c(m+1, m+1-j) words. Requiring every letter to occur is a binomial inversion, that is, evaluation of (1-z) sum_m c(m+1,m+1-j) z^m at z = 1/2. The Gessel-Stanley identity for that diagonal turns the value into sum_i E2(j,i) 2^i.

**Our check.** `check_extremal.py`: direct count equals the right side for j = 1..6 (2, 10, 82, 938, 13778, 247210), and the block formula equals it for j = 1..40.

**Not opened.** OEIS, Zenodo, the Palomar registry, Semantic Scholar and the journal version (doi:10.26493/2590-9770.1883.9e1, cited from item 1). The Gessel-Stanley paper (J. Combin. Theory Ser. A 24 (1978), 24-33) was not opened either; its use was tested only numerically, as above.
