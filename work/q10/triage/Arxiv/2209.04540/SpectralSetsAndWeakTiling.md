# NowhereDenseSpectralSet.exists_nowhereDense_spectralSet (KLM Problem 7.1)

Status: NOT RESOLVED. The notes below are elementary reductions, unreviewed and not claimed to be new.

## Formal statement
There are d >= 2 and a bounded, measurable, nowhere dense set Omega in Fin d -> R with volume > 0 that is
spectral (`isSpectral`: positive finite measure, some Lambda whose exponentials are pairwise orthogonal in
L^2(Omega) and have dense span). No flaw found: the null-set case is excluded, boundedness is assumed (KLM 6.3
gives unbounded examples), topological nowhere density is the source's notion. If Omega works in dimension d,
Omega x [0,1] works in d+1, so the statement is "there is an example in some dimension".
Expected answer in the source: no such set. The formal statement asserts existence.

## Conventions
Omega bounded, |Omega| > 0. Gamma is a full-rank lattice, Gamma* its dual, D a fundamental domain of Gamma*,
N_y = {g in Gamma* : y+g in Omega} (finite) for y in D.

## Lemma 1 (fibres; standard)
If Lambda = B + Gamma (B a set of representatives mod Gamma), then Lambda is a spectrum of Omega iff for a.e. y in D
the vectors (e_b)_{b in B} restricted to N_y form an orthogonal basis of l^2(N_y), and N_y is non-empty.
Then |N_y| = |B| a.e., so Omega multi-tiles by Gamma* at level |B| and is not nowhere dense.
Proof. <e_b, e_{b'+gamma}> over Omega is the gamma-th Fourier coefficient on D of y -> <e_b,e_b'>_{N_y} (up to a
unimodular factor). Orthogonality of Lambda for b != b' and all gamma gives fibrewise orthogonality a.e.; in particular
|B| <= |N_y| when N_y is non-empty, so B is finite. Parseval for f in L^2(Omega) reads
|D| sum_b int_D |<f_y,e_b>|^2 dy = |Omega| ||f||^2. Replace f by f times bounded Gamma*-periodic functions, for f in
a countable dense family: for a.e. y with N_y non-empty, |D| sum_b |<u,e_b>|^2 = |Omega| ||u||^2 for all u in
l^2(N_y). So the e_b are complete, |B| = |N_y|, and |D||B| = |Omega|. But |Omega| = |B| * |{y in D : N_y non-empty}|, so N_y is
non-empty a.e. The converse is the same computation backwards. Finally, a bounded nowhere dense set cannot
multi-tile at positive level: finitely many translates would cover a ball up to a null set, while their union
is nowhere dense.
Consequence: a set as in Problem 7.1 has only spectra without a full-rank lattice of periods.

## Lemma 2 (stability; standard)
If Omega_n lie in one ball, are spectral, and 1_{Omega_n} -> 1_Omega in L^1 with |Omega| > 0, then Omega is spectral.
Proof. Take spectra Lambda_n. The transforms of 1_{Omega_n} converge uniformly and are non-zero on a common
neighbourhood of 0, so the Lambda_n are uniformly separated; pass to a weak limit Lambda. Orthogonality passes to
the limit. For f bounded with support in the ball, put f_n = f 1_{Omega_n}; then f_n -> f 1_Omega in L^2. By
the Plancherel-Polya inequality, with a constant depending only on the ball and the separation, the
sum over Lambda_n of |(f_n - f 1_Omega)^|^2 tends to 0, and the tail over |lambda| > R of |(f 1_Omega)^|^2 is
small uniformly in n. So Parseval passes to the limit.

## Lemma 3 (the approximants must be non-tiles)
In Lemma 2, if Omega is nowhere dense then only finitely many Omega_n tile. More generally, for each fixed l only
finitely many Omega_n multi-tile at level l by some translation multiset T_n.
Proof. By volume, the number of points of T_n in a fixed ball is bounded uniformly in n. A weakly convergent
subsequence T_n -> T gives sum_{t in T} 1_Omega(x-t) = l a.e., since translation is continuous in L^1. This is
impossible as in Lemma 1.

## Lemma 4 (mixing)
If Omega, Omega' are bounded with a common spectrum Lambda = B + Gamma, and P is measurable and Gamma*-periodic, then
(Omega cap P) union (Omega' minus P) has spectrum Lambda (Lemma 1, fibre by fibre).

## A route to a positive answer, and where it stops
Alternate mixing with a change of the common periodic spectrum: from Omega_n (a finite union of grid cubes) pick
a spectrum Lambda_n of it, a second set Omega_n' with the same spectrum that avoids all holes made so far and
misses a cube in a prescribed ball, and mix with P of very small density. By Lemma 2 the limit is spectral; if
the holes survive for every ball of a countable base, it is nowhere dense. What is missing is the choice of
Omega_n' at every step:
- keeping Lambda_n fixed fails, since all sets then multi-tile by one lattice (Lemma 1);
- from some step on every Omega_n must be a non-tile (Lemma 3), with multi-tiling levels tending to infinity.
Mixing sets that share a spectrum but no tiling complement is the mechanism T. Zhang uses for a spectral non-tile
in the plane (arXiv 2607.15632v1, abstract and introduction read, proof not checked), but that is one step with a fixed period.
I found no way to iterate it with measure bounded below in a bounded region. A finite-group test question:
are there spectral sets A_n in finite abelian groups G_n with |A_n|/|G_n| >= c > 0 for which the least number of
translates of A_n covering G_n is unbounded? I have not answered it, and did not run a computation.

## Sources
Read: KLM v3 (sections 1.6, 6.3, 7.1 in extract), formal-conjectures main (statement unchanged since #6482).
Extracts only: web search results, which show no resolution. arXiv 2408.15361, 2506.23631 and 2609.34852: text searched for
"nowhere (dense)" only, no hit.
Not opened: issues 3520, 5228, 6457, 3523 and the GitHub issue/PR search (API rate limit); Zenodo, Palomar (blocked).
