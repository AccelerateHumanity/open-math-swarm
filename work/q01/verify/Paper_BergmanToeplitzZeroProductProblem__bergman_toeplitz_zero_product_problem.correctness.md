# Referee report (correctness): bergman_toeplitz_zero_product_problem

Verdict: NOT REFUTED. The partial theorem and its corollary hold under my check. The target stays open.

## Formal statement
Matches the write-up. Normalized area on the open disc, kernel 1/(1-z conj w)^2 bounded in w for fixed z in the
disc, h in A^2 and bounded symbols: all integrands integrable, T_g h in A^2, no junk values. The partial result
does not prove or refute the Lean statement, and the claim says so.

## Proof steps, rederived by hand
- Transfer: composition with an automorphism (times its derivative) is unitary on A^2 and L^2 and commutes with
  the projection. A parabolic automorphism becomes x -> x+c, scaled to 2pi. OK.
- Step 1: ||h||^2 = 2pi int |h^|^2/(2t), and (T_f h)^(t') = 2t' sum_s Phi_s(t+t') h^(t), t=t'-s>0. OK.
  In (1), T_g h need not have compactly supported transform. The write-up does not mention this; it is routine:
  move T_f to T_{conj f} acting on the test function (or use boundedness), with absolute convergence from step 2.
- Step 2: the needed inequalities Re(t_i+t_0)>0 and Re(t_k+t_0)>0 give Re theta > -min(i,k)/2. The Cauchy-Schwarz
  and Parseval bounds and locally bounded analytic convergence are correct. The region is a half-plane containing
  (0,1), so a.e. vanishing on (0,1) gives vanishing everywhere.
- Step 3: t_{j+1}(theta)=t_j(theta+1), so S_{i-1,k-1}(theta+1) is exactly the j>=1 part of S_{ik}(theta), and
  theta+1 is in (1/2,1). The remaining term is Phi^f_i(2theta+i) 2theta Phi^g_{-k}(2theta+k). The arguments are
  positive for i,k>=1. Identity theorem, Laplace uniqueness and the pairwise "or" argument are correct.
- Step 4: real f with f_s=0 (s>=1) is f_0(y); T_f is multiplication by a nonzero analytic function, hence
  injective; T_g=0 forces all g_s=0. The other case, by dense range, is also correct.

## Independent numerics (own code: work/q01/scratch/verify/bergman_corr.py, output .out)
- Fibre formula against direct 2D quadrature with the kernel -1/(pi (z-conj w)^2), symbol
  e^{isx}(1+2y)1_{y<1}, s=-2,-1,0,1,3: agreement to all 7 printed decimals.
- Crossing theta=0: S_{ik} extrapolated from nodes in (0,1) only to theta=-0.15, against
  (j=0 term)+S_{i-1,k-1}(theta+1), for (i,k)=(1,1),(1,2),(3,2), with test families Phi_s: agreement to the
  15 printed digits, with nonzero j=0 term.

## Literature (search extracts only)
- 0712.0167 (Le, all but possibly one symbol radial; general case unknown): extract supports the citation.
- 2610.26139 is about the unit BALL with harmonic symbols; 2609.20555 is the Fock space. Titles are consistent
  with the write-up; I did not see the sentence it attributes to 2610.26139.
- 2612.14363 is "Finite Rank Toeplitz Products on Analytic Bergman Space". My extracts did NOT show the "finite
  angular Fourier expansion" theorem, so that attribution is unconfirmed (not contradicted).
- No extract showed a resolution of the disc problem or this periodic-symbol statement. This does not establish
  novelty.
- PR 11412 (local clone): adds only the 129-line statement file. Confirmed.

Not opened: arxiv.org, zenodo.org, Palomar registry, Semantic Scholar, or the full text of any paper.
