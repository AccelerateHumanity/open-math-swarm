# Novelty/literature check: Arxiv.«1907.07733».QuantumMDS.quantum_mds (partial: d=3 and d=4 cases)

Verdict: not refuted. The claim is consistent with the literature, and the cited sources say what the write-up says they say.

## Checked in full text (bulk arXiv copies)
- 1907.07733v2 (Huber-Grassl). Theorem 10 (l.913) gives n <= D^2+d-2 for any QMDS code with d>=3, stabilizer or not. Conjecture 12 (l.1179) is stated as claimed. l.1190-1194 say d=3 is confirmed and "Conjecture 12 is still unresolved for d > 3". l.553 says "all QMDS codes are pure [17,45]".
- 1512.04826v1 (Penttila-Van de Voorde), p.1: "a pseudo-arc in PG(3n-1,q) has at most q^n+1 elements if q is odd, and at most q^n+2 if q is even" [Thas 1971]. With r=p odd and m=2h this gives n <= q^2+1, as claimed.
- 2012.06183v1 (Ball-Gamboa-Lavrauw). Theorem 1 is the stabilizer/additive self-orthogonal MDS correspondence. Section 7 proves QMDS for q in {2,3}.
- 2007.05992v3 (Ball-Centelles-Huber). Research Problem 6 is the additive MDS conjecture. Notably, at l.4191 they state the quantum MDS conjecture only for 5 <= d <= q^2-1. This implicitly treats d=4 (an additive dimension-3 MDS code over F_{q^2}) as settled by the classical k=3 (Thas pseudo-arc) bound. That supports the write-up's remark that the d=4 case is folklore.

## Argument check
- With d=4 we have |C| = q^6 = (q^2)^3.
- Assuming purity, the dual C^perp has no nonzero word of weight <= 3. That holds iff any three blocks G_i, G_j, G_l give a 6h x 6h matrix of full rank. So the column spaces form a pseudo-arc of (2h-1)-spaces in PG(6h-1,p), and Thas's bound applies.
- n = q^2+2 with q even is exactly the WithinBound exception, since k = n-6 = q^2-4.
- The k=0 case is impossible for odd q (n=6 would need q^2=4).
- The formal statement matches the standard [[n,k,d]] stabilizer definition. Because d is IsLeast, the code distance is exact.

No gap that is not routine to fill.

## Searches
I ran several WebSearch queries on the quantum MDS conjecture, its d=4 case, and the Thas bound for additive MDS codes. None showed a full resolution of Conjecture 12 or a contradiction of the d=4 claim. Hits included:
- the FC issue #10337 (lists the problem as open);
- arXiv 2209.09767 and 2406.08916 (additive MDS codes);
- arXiv 2602.23130 (pseudo-arcs approaching Thas's bound);
- arXiv 2612.17724 (constructions with d>q+1, not a bound).

A search extract mentions announced proofs of the classical MDS conjecture for even q (arXiv 2610.28208, Palomar record). These concern linear codes and do not settle the additive/stabilizer case. I did not read them.

## Not opened
Thas 1971 original; Rains 1999 (purity taken from its citation in 1907.07733); the Palomar registry; Zenodo; Semantic Scholar; arXiv 2610.28208 and 2612.17724 (seen only as search extracts).

The sources I could reach show no earlier full resolution of the conjecture. The d=4 case appears to be implicitly known (Ball-Centelles-Huber state the open conjecture only for d>=5).
