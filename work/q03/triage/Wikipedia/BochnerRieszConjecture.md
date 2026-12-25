# BochnerRieszConjecture: both open statements are settled in the literature (OpenAI, October 2026)

## Formal statements
`BochnerRiesz.bochner_riesz_conjecture`: for n >= 4, real p > 1 (NNReal) and delta > max(n|1/2-1/p|-1/2, 0),
there is C > 0 with ||B_delta f||_p <= C ||f||_p for every Schwartz f on R^n, where
B_delta f(x) = int F f(xi) (1-|xi|^2)_+^delta e^{2 pi i x.xi} dxi.
`BochnerRiesz.bochner_riesz_conjecture₃`: the same for n = 3.
All quantities are real, p is finite, delta > 0; we found no edge case or junk value. The statements say what is intended.

## Resolution
- OpenAI, *Local smoothing for the Euclidean wave equation*, 25 Oct 2026, repository openai/math (read at commit
  25d68c071b4859f800ddbe07a3d51f37830104d2). Theorem "Bochner-Riesz means" (label thm:bochner-riesz): uniform L^p bounds in
  the radius for all n >= 2, 1 <= p <= infinity, alpha > max(0, n|1/p-1/2|-1/2).
- Lean: `OAI.Analysis.Fourier.LocalSmoothing.Comparator.bochner_riesz` in
  `lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean`, same range.
- n = 3 only, separately: OpenAI, *Bochner-Riesz multipliers in three dimensions*, 24 Sep 2026.
- Exposition by another author: Xiangyu Wang, arXiv:2611.30274, presents the proof of the local smoothing theorem and
  recalls that local smoothing implies Bochner-Riesz.

The docstring of the Formal Conjectures file mentions only the September n = 3 paper.

## Why it settles these exact statements
The Lean theorem uses angular frequency and an arbitrary radius R > 0. Substituting xi = 2 pi eta, its operator with
R = 2 pi is exactly `bochnerRieszMean`: the Jacobian (2 pi)^n cancels the normalisation (2 pi)^(-n), and the two symbols
agree because delta > 0 (so 0^delta = 0). Its hypothesis on delta is the same since (p^{-1}).toReal = 1/p.
This is proved in `lean/Wikipedia_BochnerRieszConjecture/bridge.lean`: with the OpenAI statement copied as a proposition
`OAIBochnerRiesz`, `Swarm.conditional_four` and `Swarm.conditional_three` derive the two targets from it. The file compiles
against the checker's Mathlib (probe mode), with axioms propext, Classical.choice, Quot.sound only.
It is conditional and is NOT an accepted proof of the targets.

## What was and was not checked
- We did not build the OpenAI development. A text scan of the 2261 modules in the import closure of its Comparator file
  (about 188,000 lines without comments) found no sorry, admit, axiom, native_decide, unsafe, macro, elab,
  implemented_by, extern. A scan is not a kernel check.
- We did not check the paper's proof line by line; we read its introduction and the Bochner-Riesz section.
- We found no report of an independent build or of peer review.
- Zipeng Wang, arXiv:2501.12742 (v8, 25 Nov 2026), also claims a proof in all dimensions by another method. Not checked,
  and not relied on here.
- GitHub issue/PR search was rate limited; Zenodo and the Palomar registry were unreachable. Not searched.
