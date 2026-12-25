# Referee report: Conjecture 6.1 of arXiv:2609.26752

**Verdict: not refuted. The proof is correct and complete over every field.** One bookkeeping error in the write-up (below) does not affect it.

## Statement
Compared with page 26 of the PDF (v1): same hypotheses (4 <= n < m-1), same formula. The paper has no restriction on K.
Conjecture 6.4 of arXiv:2512.10812 (beta_j(n,n+1) independent of n for j <= n-3) does follow.

## Proof, step by step
1. Reduction mod x_m: valid (x_m is a nonzerodivisor on Q and on the domain K[S]). Ap(S,m) re-derived, including 2m+n = (m+1)+(m+n-1) and 2m+n+1 = (m+2)+(m+n-1), which need 2 and n-1 in A (n >= 4). Products of three generators lie in m+S. Hilbert function (1, m-3, 2). Correct.
2. Two strands: the comultiplication Lambda^j V -> Lambda^{j-1} V (x) V is injective for j >= 1 in every characteristic. Correct.
3. Dualising: f_j = xi_{n-j}, g_j = xi_{n+1-j} for 2 <= j <= n-1, g_1 = 0 (n is not in A), both 0 for j >= n+2. The common sign is harmless. Splitting over Lambda W_0 with dim W_0 = m-n-2 is correct.
4. Pencil lemma: the cases r = 0, 1 are immediate. For r >= 2, b(Sc,c) = 0 follows from a being alternating; polarisation gives b_{i+1,j} = b_{i,j+1} and b_{N,j+1} = 0. The three cases s >= N+2, s = 2i, s = 2i+1 cover every anti-diagonal. No division by 2. Correct.
5. Formula: re-derived from the Hilbert series and checked coefficient by coefficient for all m < 80, all n, all d.

## Own computations (`referee/ref_check.py`)
* Squarefree divisor complexes for K[S] itself: all 10 pairs with m <= 9, characteristics 2, 3, 32003: agree with the conjecture.
* Pencil lemma, N = 3..8, characteristics 2, 3, 5, 32003: agrees.
* Deliberately altered versions of the formula, of the lemma and of the closed form of beta_{p,p+2} are all rejected by the script.
* The author's `check_betti.py` was rerun for m <= 9, and `koszul_check.py` for m <= 11 (last lines inspected only): agree.

## Correction needed
The write-up says "all 20 pairs 6 <= m <= 9, 4 <= n <= m-2". There are **10** such pairs (1+2+3+4), and check_betti.py prints 10 per characteristic. The figure 36 for m <= 13 is right.

## Prior art
No earlier solution found. cloud/prior.py gave one hit, issue 27370 of the-omega-institute/trureturing; its title concerns Question 6.2 (Golodness of Gamma_m(2,n)), a different problem. The issue text could not be opened; in that repository only file names were searched, not contents. Web searches returned only the source paper, 2512.10812, 2507.11738, 2512.18136 and unrelated work (seen as extracts).
Not searched: Zenodo, Palomar, Semantic Scholar (blocked); some GitHub queries failed on rate limits. Novelty is therefore likely, not certain.

## Lean
draft.lean was read, not compiled. It is a statement with `sorry`, not a formal proof.
