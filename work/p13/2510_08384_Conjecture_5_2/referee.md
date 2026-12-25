# Referee report: Conjecture 5.2 of arXiv:2510.08384v2

**Result: not refuted.** The statement holds, as a direct consequence of Adams' 1985 theorem.

## Statement
Compared with Section 5.2.1 of v2: it is the paper's Conjecture 5.2. (The introduction states it without the hypothesis that the sum is hyperbolic; the proof covers that form too.)

## Steps
- **Step 0 (one puncture).** Definition 2.5(1) says knitting is done "in the thickened rectangle avoiding the edges"; Definitions 2.5(3) and 2.6 do not repeat this for later rows. For one-row swatches the reading is also forced by Section 4: Definition 4.1 glues any m x n and m' x n swatches by matching punctures, and Section 4.2 takes the n-component trivial swatch as the identity. That swatch has n punctures on the green annulus, so every m x n swatch must have n, and one-row swatches have 1. The write-up does not give this argument; it should. Figures 9 and 19 (viewed) agree.
- **Step 1 (incompressible).** Re-derived. An essential simple closed curve on a thrice-punctured sphere is parallel to a puncture. Two punctures give m, nonzero in H_1(T^2 x I); the third gives a meridian of K, nonzero in H_1 of the link complement. Correct.
- **Step 2 (gluing).** The hypotheses of the quoted theorem hold: both pieces orientable, hyperbolic, finite volume; one incompressible embedded thrice-punctured sphere in each; both gluing maps compatible with the orientation of T^2 x I. The three-step outline (geodesic representative, every gluing map isotopic to an isometry, complete glued metric) is correct, and rigidity makes the volume well defined. Any twisting ambiguity in "gluing the punctures" does not affect the volume.
- **Hyperbolicity of the sum** is indeed automatic.

## Independent computation
`referee/belted.py` uses a different construction: random planar words of cups, caps and crossings on two strings, closed up, with a belt around the two strings. The strings may be knotted or linked, so this tests general belted sums, not only swatches. 16 words with 16 distinct volumes (5.33 to 15.95) gave 136 pairs, all with positively oriented solutions and all additive within 1e-6. These are SnapPy floating-point values, not interval-verified. A first version of the script stopped with an error because it admitted words that do not run straight through; those are now excluded. That first run also met the volume 10.666979 listed for the knit in the paper's table.

## Prior art
- GitHub: one hit, pull request 344428 in lefttosolve2/open-math-agents. Its files were opened: it proves Remark 1 of the paper (SL(2,Z) acts on T^2 x I), not this conjecture. The phrase query "knitted swatch hyperbolic volume" returned nothing; the other phrase queries were rate-limited.
- Web searches by content, title and authors found no published proof of the conjecture.
- Not searchable from here: Zenodo, Semantic Scholar (citations), the Palomar registry.
- The mathematical content is Adams' theorem from 1985. The novelty is only the observation that it applies.

## Limits
Adams' paper was not opened by me either. I read the statement of its Theorem 4.5 in arXiv:2311.13540 (Section 4) and the geodesic theorem in arXiv:1912.13299 (Theorem 4). A search extract describing the abstract of Adams' paper agrees with both. The Lean files contain no proof of the conjecture (one `sorry` each); I did not compile them.
