# arXiv:2503.16403, Conjecture 7.10 (route A) - already solved, not by us

**Source.** L. Ferroni, A. H. Morales, G. Panova, *Skew shapes, Ehrhart positivity and beyond*, arXiv:2503.16403v3, Conjecture 7.10.

**Statement.** For strict partitions mu contained in lambda, the cell poset Q of the shifted skew shape lambda/mu satisfies |lambda/mu|! Omega(Q;t) in Z_{>=0}[t].

**Verdict: already_solved (true).** Tomás Correia, *Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes, and Periodic Skew Diagrams*, v1.0, 17 December 2026, doi:10.5281/zenodo.25343714, theorem `thm:shifted`. We read the LaTeX source in github.com/Toolbloxindex/solved-problems, folder research/width2-shifted-cylindric-order-positivity, commit 1f43f2f. The Zenodo page could not be opened from this machine. The paper is an unrefereed preprint, and we did not check its other results (Conjectures 7.1 and 7.9). We learned of it through route B while working on our own formula.

**What it proves.** For a connected shape that meets the diagonal, with empty outer rows trimmed and first outer part L: c_1 >= 2^(L-1) B(L,L) > 0, with equality only for the full staircase. Shapes missing the diagonal are ordinary skew shapes. Theorem 3.4 of the source then gives all coefficients. We read the section on shifted skew shapes step by step and found no gap.

## What was done here

1. *Exhaustive search.* `stair3.cpp` computes c_1 = (log zeta)(mu, lambda) in the lattice of strict partitions, modulo three primes, with CRT. For all mu inside lambda with lambda_1 <= 13 (up to 91 cells; 12093004 pairs with c_1 > 0, 7957104 with c_1 = 0) there is no negative value (`stair3_n13.txt`). A run for lambda_1 <= 14 was stopped once the proof was found.
2. *A separate formula* (`fast.py`; derivation only sketched). Let n = lambda_1, m = l(mu) < l(lambda), and pad lambda by one zero if l(lambda) - m is odd, giving l' parts. In the lattice-path Pfaffian the row of lambda_1 vanishes at t = 0, so for connected shapes
   c_1 = sum_{j=2}^{l'} (-1)^j q_{j,m}(n, lambda_j) N_j,
   where N_j counts path families with one drop each, and q_{j,m} is the Bernoulli functional h^k -> B_k applied to F_j(h-m), with
   F_j(h) = C(h+n-1,n-1) C(h+j+b-2,b) - C(h+j+b-2,b-1) C(h+n-1,n), b = lambda_j.
   It agrees with the exact values for all 9707 connected shapes with lambda_1 <= 8 (`check.py 8`), a count that includes l(lambda) = m.
3. *Check of Correia's formula* (`verify_known.py`, output in `verify_known.txt`). His linear-term formula and lower bound agree with exact values for all 2353 connected shapes with lambda_1 <= 7 that meet the diagonal, where his counting lemma was also tested. Formula and bound agree with formula 2 on 2000 random connected shapes with up to 230 cells.

**Remaining uncertainty.** The proof is recent and unrefereed, and no Lean formalization was made here.

**Other references.** arXiv:2611.19371 (straight shifted shapes; per the brief, not re-read here).
