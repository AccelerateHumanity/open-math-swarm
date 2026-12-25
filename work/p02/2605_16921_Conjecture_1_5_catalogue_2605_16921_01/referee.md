# Referee report: Conjecture 1.5 of arXiv:2605.16921

**Outcome: no flaw found (not refuted).** The disproof holds for every d >= 2, given Howe-Moore and Siegel's mean value theorem.

## Statement
Compared with Section 1.3 of the paper (v1). The wording matches, and so do the definitions: a point process is a random element of M(R^d); a cut-and-project set is the projection of L cap (R^d x W), with L a translate of a lattice and W compact of positive measure; ASL_d(R) acts in the standard way on R^d. Conjecture 1.6 is also quoted correctly in substance.

## Steps re-derived
- Invariance: (x,h) -> (gx+hv,h) has determinant det g = 1, is a homomorphism in (g,v), and sends x/h to g(x/h)+v. Correct.
- Local finiteness: the cone over a bounded set with 1<=h<=3 is bounded, and Siegel gives finite intensity. Correct.
- Mixing: v -> T_{1,v} is a closed noncompact subgroup of the simple group SL_{d+1}(R). Howe-Moore applies.
- Infinite, not Poisson: the midpoint lies in L, its height is in [1,3], and its projection is a strictly convex combination of two distinct points. A Poisson process on R^d, d>=2, has a.s. no three collinear points. Correct.
- Step 1: c(delta) is finite, constant by transitivity of SL_d(R) on nonzero vectors (d>=2), and 0 by the pair count with truncation. Correct.
- Step 2: J is a translation-invariant function of S, so P(Lambda in ., J in A) is translation-invariant and dominated by the law of Lambda; ergodicity gives independence. Neither ergodicity of S nor independence of S and Lambda is used. Correct.
- Steps 3-4: D is locally finite, hence countable; Fubini applies. A single intersection point would have a finite translation-invariant law. Correct.
- S-S is contained in pi(L_0 cap (R^d x (W-W))), which is locally finite. This covers every S allowed by the paper.
- Consistency with the paper: its remark that R^d is not ergodic on cut-and-project examples agrees with this disjointness.

## Own computation
`referee/ref.py` (d=2, 6000 random index-p sublattices of Z^3, p=1000003, rescaled to covolume 1; these approximate Haar measure). Mean number of vectors over the window [-1,1]^2: 34.87, Siegel value 34.67; after applying one T_{g,v}: 34.82. Number of distinct points: mean 30.1, variance 23.3 (equal for a Poisson process). In all 5948 windows with at least 9 points, the first 9 contained a pair whose midpoint gives a third point. This is a sanity check, not part of the proof.

## Prior art
- Open Math Agents PRs 248115 and 112605 (Lean files read from git): d=1 only, using the empty configuration and a half-half mixture of the empty configuration with a random translate of Z. They do not treat d>=2 or a nontrivial process.
- Issue 262821: only its title was seen (GitHub API not enabled for that repository). PR 112560 is the Lean statement.
- Marklof, arXiv:1408.1307, conclusions: asks for the classification of ASL(d,R)-invariant processes; this example is not mentioned there.
- Six web searches gave nothing that settles the conjecture. Only extracts were seen for those hits, apart from the papers named here.
- Not searched: Zenodo, Palomar, Semantic Scholar. Some GitHub phrase searches were rate limited. Novelty is therefore not certain.

## Minor remarks
- The write-up can now say that PR 248115 was read, and should also mention PR 112605.
- The Lean draft still has `sorry` in the main theorem; it was read but not compiled here.
