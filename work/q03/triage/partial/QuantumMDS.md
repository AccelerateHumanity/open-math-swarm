# Arxiv/1907.07733/QuantumMDS.lean -- quantum_mds (Huber-Grassl Conjecture 12)

## Formal statement
For a finite field F (q = Nat.card F), p prime with [Algebra (ZMod p) F] (this forces char F = p),
an additive subgroup C of (F x F)^n, and k, d with 3 <= d, if IsStabilizerQMDS p C k d (meaning
n+2 = k+2d, |C| q^k = q^n, C is contained in its trace-symplectic dual, and d = min weight of
dual \ C (k > 0) or of dual \ {0} (k = 0)), then
n <= q^2+1, or (q even, n = q^2+2, k+4 = q^2, d = 4).

## Formalization check
No flaw found. The trace-symplectic form is nondegenerate over F_p, so |C^perp| = q^{2n}/|C|.
The data is exactly an [[n,k,d]]_q stabilizer code (Ketkar-Klappenecker-Kumar-Sarvepalli, Thm 13),
and QMDS means k = n-2d+2. For k = 0 the size condition forces C = C^perp.

## Status
The statement is open in general. Huber-Grassl (2020, Sect. 11) say it is "still unresolved for d > 3".
Ball-Centelles-Huber (arXiv 2007.05992, Research Problem 6) list the underlying additive MDS conjecture as open.
Known cases:
* d = 3 (Huber-Grassl Theorem 10: n <= q^2+d-2; this holds for any QMDS code with d >= 3).
* q in {2,3} (Ball-Gamboa-Lavrauw, arXiv 2012.06183, Sect. 7).

## Partial result (assembled from known theorems): the case d = 4 holds for every q
We checked the argument by hand. We did not find it stated in the sources we could reach.
It needs nothing new: three published theorems combine to give it.

Let d = 4, so k = n-6 and |C| = q^6 = p^{6h}, where q = p^h.

1. By Huber-Grassl Theorem 10, n <= q^2 + d - 2 = q^2 + 2. If n <= q^2+1 we are done.
   So assume n = q^2+2, and hence k = q^2-4.
2. If q is even, then (Even q, n = q^2+2, k+4 = q^2, d = 4) holds, and WithinBound holds.
3. If q is odd, we show that n = q^2+2 is impossible.
   - k = 0 would give n = 6 = q^2+2, which is impossible for odd q. So k > 0.
   - QMDS codes are pure (Rains, "Nonbinary quantum codes"; cited in Huber-Grassl p.5, "all QMDS codes are pure").
     So every nonzero word of C^perp has weight >= 4.
   - Write the symplectic form per coordinate as <x_i, y_i> = x_i^T J y_i, with J an invertible 2h x 2h matrix over F_p
     (after choosing an F_p-basis of F x F).
     Let G = [G_1 | ... | G_n] be a 6h x 2hn generator matrix of C over F_p.
     Then x is in C^perp iff sum_i G_i (J x_i) = 0.
     Weight >= 4 for nonzero words of C^perp says: for any three distinct coordinates i, j, l there is
     no nontrivial relation G_i u + G_j v + G_l w = 0. That is, rank [G_i G_j G_l] = 6h.
     So each U_i = colspace(G_i) has dimension 2h, and any three of them span F_p^{6h}.
     Hence {U_1, ..., U_n} is a pseudo-arc of (2h-1)-spaces in PG(3(2h)-1, p).
   - Thas (1971; restated in arXiv 1512.04826, p.1 and arXiv 1407.8415): a pseudo-arc of (m-1)-spaces in
     PG(3m-1, r) has at most r^m+1 elements if r is odd. With r = p odd and m = 2h this gives n <= p^{2h}+1 = q^2+1.
     This contradicts n = q^2+2.

So quantum_mds holds whenever d = 4 (and also d = 3). Self-orthogonality is not used in step 3.
Equivalently, by Ball-Gamboa-Lavrauw Theorem 1, the stabiliser code gives an additive (n, (q^2)^3, n-2)_{q^2} MDS code.
For q odd, additive MDS codes of dimension 3 obey the MDS conjecture by Thas's bound.

## What remains uncertain
* We rely on Rains's purity theorem, Huber-Grassl Theorem 10 and Thas's pseudo-arc bound as published.
  For Thas's bound we read the restatement in arXiv 1512.04826, not Thas's original paper.
  We did not open Rains's paper; the claim comes from its citation in 1907.07733.
* This partial result is probably folklore among experts. We do not claim it is new.
* There is no Lean proof: it would need Thas's theorem, purity and the Huber-Grassl bound, which is far beyond a short proof.
* The general case d >= 5 amounts to the MDS conjecture for additive self-orthogonal codes over F_{q^2}.
  This is open (Ball-Centelles-Huber, Research Problem 6). Tractability 1.

## Sources
Read: arXiv 1907.07733v2, 2012.06183v1, 2007.05992v3, 1512.04826v1 (full text via the bulk copy);
FC main branch (file as merged by PR #10338, derekste).
Not opened: Thas 1971 original, Rains 1999; the Palomar registry, Zenodo and Semantic Scholar were blocked.
