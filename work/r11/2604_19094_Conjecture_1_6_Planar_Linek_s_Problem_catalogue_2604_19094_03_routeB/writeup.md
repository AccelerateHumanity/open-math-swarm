# Planar Linek's Problem (arXiv:2604.19094, Conjecture 1.6), route B

## Source and statement
Chan, Heilman and Panova, *Independent Sets and Continued Fractions*, arXiv:2604.19094v1. Conjecture 1.6 states that every positive integer
n is i(G) for some connected planar simple graph G. Here i(G) counts independent sets including the empty set, and the empty graph counts as
connected planar, so it gives n = 1. The brief states this correctly.

Known results, from reading the paper:
- Theorem 1.5: I_pla has density 1. It follows from Prop. 4.1 (every q in Q_5 is in I_pla) and Huang's theorem (Q_5 has density 1).
- Zaremba's conjecture for A = 5 would imply the full conjecture (paper, Section 6.2).
- Computation: Law's tree computation, together with planar graphs for the 823 values that trees miss, covers 1..3·10^7.
  Trees cover 88014..3·10^7.
- The authors write: "Local operations might not be enough."

## Prior art
- `prior.py`: the trackers list nothing for this paper. The GitHub queries were rate-limited, and Zenodo, Semantic Scholar and Palomar are blocked here.
- Two web searches found only the source paper and no later solution.
- Sources I could not open: arxiv.org abstract pages, Semantic Scholar, Zenodo and the Palomar registry.

## What I tried
The aim was a "combinatorial Zaremba" argument: an induction that steers the pair (a,b) = (#ind. sets containing v, not containing v)
of a marked planar graph to any target, using planar two-terminal gadgets with bounded matrices.

Setup (checked):
- A two-terminal planar gadget (old terminal v, new terminal w) acts linearly on (b,a) by a 2x2 matrix M = (p q; r t) with nonnegative entries.
  Here M counts the independent sets of the gadget by membership of v and w.
- Composing gadgets in series multiplies the matrices. Gluing gadgets in parallel at both terminals multiplies them entrywise (Hadamard).
  Both operations keep the graph planar if v and w lie on a common face.
- To reach a target n = a+b, work backwards. Write the state as the primitive direction h of the vector, plus the vector itself.
  Inverting M fixes the predecessor direction and forces a congruence on the predecessor vector modulo mu = gcd(M h).
- The induction closes if a finite set of "states" (direction, determinant class delta) and residue classes mod L is closed under
  some gadget's inverse.

Computations (scripts in this folder, all run here):
1. `gadgets.py`, `gadgets2.py`: all matrices of connected planar graphs on at most 7 vertices, every ordered pair of terminals,
   restricted to cofacial terminals. This gives 3631 and 3601 distinct matrices.
2. `closure.py`: closure of those matrices under series and parallel composition, with entries up to 30, 40 and 60. This gives
   3.2·10^4, 8.2·10^4 and 3.2·10^5 matrices.
3. `cover2.py`, `solve.cpp`, `full.cpp`, `fix.cpp`: greatest-fixed-point computations. Each looks for a nonempty set of
   (state, residue) pairs that is closed backwards. The search used directions with denominator up to 12, determinant classes
   |delta| up to 20, and moduli L up to 2.1·10^6, with the good set taken modulo m up to 840.
   **Every configuration collapsed to the empty set.** So in these ranges there is no such finite modular certificate.
4. `small.cpp` treats the exact small vectors that the residue sieve cannot see. When the determinant class is too small for the
   current vector, i.e. |delta| < h1 + h2 (for example delta = ±1, ±2 at h = (1,2)), every backward chain eventually leaves the
   region of positive vectors. That branch is a real obstruction and not an artefact of the moduli. With |delta| = 5 or larger
   (and 7, 8, 10, 11, ...), the exact small-vector chains do close. The residue condition still fails, as item 3 shows.

So the paper's remark holds up in a concrete sense: bounded local gadget steps of this kind, with these finite certificate shapes,
do not give a proof. This is only negative evidence about one method; it does not show the method cannot work in general.

## Verdict
no_progress. I have no proof, no counterexample, and no new rigorous partial result. Extending the finite verification beyond 3·10^7
was not attempted, and it would not be a proof anyway.

## What remains
- A certificate with unbounded moduli, or a genuinely global (non-local) planar family, would be needed.
- Alternatively, an unconditional "Zaremba up to bounded exceptions" for A = 5 together with patching.
