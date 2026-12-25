# Correctness referee: Arxiv.«1907.07733».QuantumMDS.quantum_mds (partial: d=3 and d=4)

Verdict: the claim holds; I found no flaw under the correctness lens.

## Checked
- **Formal statement.** p is prime and there is an Algebra (ZMod p) F, so char F = p. C is an additive subgroup, so it is automatically an F_p-subspace. Over F_p the trace-symplectic form is nondegenerate and alternating. From |C| q^k = q^n we get |C^perp / C| = q^{2k}, so the data is a genuine [[n,k,d]]_q stabilizer code, and d is its exact distance (IsLeast). For k=0 the distance is the minimum weight of C\{0}, which is the standard convention.
- **Huber-Grassl Theorem 10** (I read it in the arXiv text 1907.07733v2, line ~913). It covers stabilizer and non-stabilizer QMDS codes with d >= 3 and gives n <= D^2+d-2. For d=3 this is n <= q^2+1. Section 11 of the paper says the same and calls d>3 unresolved.
- **Case d=4, q even.** n = q^2+2 forces k = q^2-4, which is exactly the exception in WithinBound. The case k=0, n=6, q=2 also fits the exception.
- **Purity.** Huber-Grassl Theorem 5 states "(Rains [17]) Let Q be a QMDS code. Then Q is pure", with no restriction on k, and gives Winter's proof. In stabilizer terms, pure means every nonzero word of C^perp has weight >= d. This is the condition the argument uses.
- **Linear algebra.** C has dimension 6h over F_p, with G = [G_1 | ... | G_n] and x in C^perp iff sum_i G_i J x_i = 0. No nonzero word of C^perp has support of size <= 3 iff every triple [G_i G_j G_l] (6h x 6h) is nonsingular. Then each U_i has dimension 2h and any three span F_p^{6h}, so the U_i form a pseudo-arc of (2h-1)-spaces in PG(6h-1, p).
- **Computer check of this equivalence** (my own script, /home/user/open-math-swarm/work/q03/scratch/verify/qmds_pseudoarc.py). I used F_9 (p=3, h=2), n=5 and 300 random 12-dimensional F_3-subspaces C. For each I computed the minimum weight of C^perp by brute force and the rank condition on every triple of blocks. The two agreed in all 300 trials, but only 2 of the trials satisfied the condition, so the check is thin on that side. The Gram matrix J of the form has nonzero determinant.
- **Thas bound.** Penttila-Van de Voorde, arXiv 1512.04826 p.1: "a pseudo-arc in PG(3n-1,q) has at most q^n+1 elements if q is odd" [Thas, ref 28]. Applied with the field F_p (p odd) and n = 2h, this gives at most p^{2h}+1 = q^2+1, which contradicts n = q^2+2.
- **Consistency with Ball-Gamboa-Lavrauw** (2012.06183, Sect. 7). They state the conjecture with the d=4, q=2^h exception and the reduction to an additive (q^2+2, d-1, q^2+4-d)_{q^2} MDS code, which has dimension 3 when d=4. That matches the argument.

## Sources
- Read in full text: arXiv 1907.07733v2, 2012.06183v1 and 1512.04826v1 (the relevant passages).
- Not opened: Thas 1971 and Rains 1999. I relied on the restatements in the papers above.

## Remarks
- The d=4 consequence follows directly from known results. It may well appear in the literature already, and I make no claim that it is new.
- The general case remains open.
