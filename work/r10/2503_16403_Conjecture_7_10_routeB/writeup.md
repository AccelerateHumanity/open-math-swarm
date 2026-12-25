# arXiv:2503.16403, Conjecture 7.10 - already solved (prior work, not ours)

**Source.** L. Ferroni, A. H. Morales, G. Panova, *Skew shapes, Ehrhart positivity and beyond*, arXiv:2503.16403v3, Conjecture 7.10.

**Statement.** For strict partitions mu contained in lambda, let Q be the cell poset of the shifted skew shape lambda/mu. Then |lambda/mu|! * Omega(Q; t) has nonnegative integer coefficients.

**Verdict: already_solved.** Proved in

> Tomás Correia, *Order Polynomial Positivity for Width-Two Posets, Shifted Skew Shapes, and Periodic Skew Diagrams*, version 1.0, 17 December 2026, doi:10.5281/zenodo.25343714; supplement at github.com/Toolbloxindex/solved-problems, folder research/width2-shifted-cylindric-order-positivity (read at commit 1f43f2f).

The result is the theorem labelled `thm:shifted` ("Proof of Conjecture 7.10 for shifted skew shapes"). It is an unrefereed preprint. The same paper disproves Conjecture 7.1 and treats Conjecture 7.9; those parts were not checked here.

**What was read.** The LaTeX source in the public repository: the statement, the preliminaries, the lattice-path section and the whole section on shifted skew shapes. The Zenodo page itself could not be opened from this machine. No Lean formalization was found in the repository folder.

**Idea of Correia's proof.** Let the shape be connected with outer parts L = x_0 > ... > x_h and p nonzero inner parts.
1. By the ideal-splitting identity only c_1 >= 0 is needed. If p = h+1 the shape is an ordinary skew shape and c_1 = B(L - mu_h - h, h+1).
2. Otherwise nonintersecting paths, with the first step of each diagonal row removed, express Omega as a sum of determinants over subsets of moving sources. The exterior algebra identity prod(1+v_k) = (1+S)exp(D) isolates the linear term: c_1 = B(L-h, h+1) - sum_i W_i C_i(x_i), where W_i counts certain decreasing sequences and C_i(x) = int_0^1 (v-u) u^(L-i-1) v^(x+i-1) du, v = 1-u.
3. Replacing the shape by the full staircase only increases the subtracted sum, and telescoping gives c_1 >= 2^(L-1) B(L,L) > 0.

**Our check.** Each step of that section was re-derived by hand and no gap was found: closure under ideals, the determinant expansion and its signs, the reduction D_p -> D_(p-1), the Pascal recursion, the inversion lemma, the majorant U_i, and the final geometric sum. `check_known_proof.py` is written independently of the author's verifier. It computes the full order polynomial from the definition, and compares c_1 with the formula and the lower bound; its output is in `out.txt`. Result: for 7314 pairs (lambda, mu) with at most 10 cells and |lambda| <= 17 all coefficients are nonnegative; for the 1332 connected ones the formula for c_1 is exact and the bound holds, with equality only at the full staircases (1), (2,1), (3,2,1), (4,3,2,1), as the theorem says.

**Remaining uncertainty.** One reader's check of an unrefereed preprint; no formal proof.

**Other references.** The straight case is in arXiv:2611.19371.
