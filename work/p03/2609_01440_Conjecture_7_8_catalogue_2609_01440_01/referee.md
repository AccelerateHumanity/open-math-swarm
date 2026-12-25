# Referee report: Conjecture 7.8 of arXiv:2609.01440v1

**Result: not refuted.** I found no flaw in the proof; every step was re-derived by hand from the write-up and the paper.

## Statement
Agrees with the paper (Definitions 7.1, 7.6, 7.7, Conjecture 7.8). The claim proves it as an identity in Q(X,Y); it specializes wherever the denominators s_u are nonzero.

## Steps checked
* (A): re-derived from Theorem 6.13 (loop case, open case, empty product used for theta). (B), (D), (E): correct; the subscript in the printed Prop. 7.2 must indeed be |v|+1.
* (C): including the case where node N closes the propagating arc of largest label.
* Step 1: uniqueness of psi, orthogonality, unitriangularity, chain count.
* Steps 2, 3: E_{(iota K|iota K)} = E_{(K|K)}E_{N-1} has coefficient 1; |theta|^2 = x_{N-2}y_{N-2}.
* Step 4: E_{N-2} kills V^{1a}; E_{N-2}V^{2a} is multiplicity free over O_{N-3}; leading terms give delta = 1.
* Step 5: beta = alpha(a',a)c(a,2a')c(a',a), alpha(a,2a')beta = 1, hence t(a,2a') = y_{N-2}/t(a',a); base case, Pieri sum and alpha(a,1a) = 1.
* Step 6: the three types of cover and the common suffixes.

Inputs taken from the literature: cellularity (Thm 6.3), Thm 6.13, and Okada's semisimplicity criterion (Thm 7.4) as quoted by Hivert-Scott. Okada's 1994 paper was not opened.

## Own computations (`referee/`)
* `check.py N`: builds all N! diagrams, gets the structure constants by rewriting with the defining relations (not Theorem 6.13), computes phi from E_{(H|H)}, and compares the determinant with the product over chains. Agrees for every word of rank 1..8 (dimension <= 105), at 3 random points modulo 2^31-1 for N <= 7 and 2 points for N = 8. The nonzero entries for 212 are those of Example 7.10.
* `table.py`: symbolic comparison with ten rows of Appendix B (21, 121, 211, 22, 1121, 1211, 122, 2111, 212, 221). All agree except 211, where the paper prints +x1*y2 in the last factor and the formula gives -x1*y2. The Gram determinant computed in `check.py` agrees with the formula, and the paper's own row 1211 has the minus sign, so this is a misprint in the table. The write-up should mention it.
* `verify.py 7 6` of the claimant was rerun: all True. (Its rank 8 run was not repeated.)

## Minor remarks
* The write-up does not mention the misprint above.
* The Lean file is only a statement with `sorry`; it was read in part and not compiled here.

## Prior art
`prior.py` and several web searches gave no proof of 7.8. The hits (the-omega-institute/trureturing PR 12232, a lean4human PR) concern Conjecture 7.9; I saw only search extracts of them, which say that 7.8 is not addressed. arXiv:2609.21607 and 2404.16733 were searched for "Gram": no proof. Not searchable from here: Zenodo, the Palomar registry, Semantic Scholar. My extra direct GitHub issue searches failed (rate limit), so GitHub is covered by `prior.py` only.
