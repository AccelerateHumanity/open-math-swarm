# Kourovka 1.20: literature check of the partial claim

Verdict: **not refuted** under the literature lens. The claim is partial and does not settle the target. The sources I could reach show no earlier resolution and no contradiction with a known theorem.

## Read directly
- Kourovka Notebook, arXiv:1401.0300v51 (30 Nov 2026), text searched: 1.20 is in the main list with no comment or solution mark. This matches the claim.
- Merge commit 5a4be620 (PR 9192) in formal-conjectures: it claims only Dedekind, simple, order pq and S_3. This matches the claim.
- Issue 1910, first part of the body (later part not read, rate limit): calls the problem open and lists Dedekind groups as a trivial case. The claimant had read only the title.
- arXiv:2607.17477v2, "On Some Problems from the Kourovka Notebook" (eight solutions), searched by text: 1.20 does not appear.
- arXiv:1504.00645v1, text near line 1904: for p^a != 8 the subgroup lattice of M_{p^a} is isomorphic to that of Z_{p^(a-1)} x Z_p. With a = 3 this is the lattice coincidence used in Theorem 2, so that ingredient is known and should be cited.

## Seen only as search extracts
- R. Schmidt, Normal subgroups and lattice isomorphisms of finite groups, Proc. London Math. Soc. (3) 30 (1975) 287-300.
- F. Menegazzo, Normal subgroups and projectivities of finite groups, Rend. Sem. Mat. Univ. Padova 59 (1978) 11-15 (end page not checked).
- M. A. Taitslin, Elementary theories of lattices of subgroups, Algebra i Logika 9 (1970) no. 4, 473-483.
- M. I. Kargapolov, On the elementary theory of lattices of subgroups, Algebra i Logika 1 (1962) no. 3, 46-53.

The first two concern images of normal subgroups under projectivities, which is the invariance condition for finite groups. The last two concern the first-order theory of subgroup lattices. The write-up cites none of them. The extracts show nothing that settles 1.20 or contradicts the claim, but the papers were not read.

## Consistency check of Theorem 2 by hand
- p odd: the p-power map on M_p is a homomorphism, so the lattice has the stated shape, and the non-normal subgroups are exactly the p atoms other than the Frattini subgroup.
- Subgroups of the restricted product are products of their primary parts, so L(G) is the full product of the L_p.
- L_p is indecomposable and the sizes 2p+4 differ, so lattice automorphisms act factor by factor and preserve normality.
- Rank-k equivalence passes to products, so the two test elements agree on every rank-k formula. No false step found.
- Theorem 1 is the standard fact that automorphism-invariant subsets of finite structures are definable. I read part of the Lean file and did not compile it.

## Limits
- Not opened: Zenodo, Palomar registry, papers citing the Notebook, Schmidt's book, the four papers above.
- GitHub searches were mostly rate limited, including those for pull requests naming kourovka_1_20.
- So prior publication of the partial results cannot be excluded. The claimant says the same and makes no novelty claim.
