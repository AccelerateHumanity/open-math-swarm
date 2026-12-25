# Kourovka 1.20, target kourovka_1_20: correctness referee

Verdict: **not refuted**. The partial claim holds as stated. It does not settle the target, and says so. AI-generated.

## Checked by hand
- **Finite case.** Definable implies invariant under Aut L(G). Conversely, a finite poset with a marked point is described up to isomorphism by one formula, and the disjunction over normal H works. I read `partial_finite.lean`: `finite_iff` uses the problem file's own `IsNormalLatticeDefinable` with no extra hypotheses. I re-ran `--probe`: exit 0, axioms propext, Classical.choice, Quot.sound.
- **Lattice L_p.** For p odd and class at most 2, g -> g^p is a homomorphism with kernel Omega of order p^2 and image Phi of order p. Subgroups of order p^2 are maximal, so contain the Frattini subgroup Phi; those other than Omega are cyclic. This gives 2p+4 elements and the stated order in both groups. In M_p exactly the p atoms other than Phi are not normal.
- **Invariance for the restricted product.** Orders are coprime, so L(G) is the full product of the L_p, and normality is coordinatewise. L_p is indecomposable: join-irreducible c_j lie in one factor, any two of them meet in Phi != 0 and join to 1. The write-up's statement that direct factors of L(G) are products over sets of primes is terse but standard: central elements of a product of bounded lattices are computed coordinatewise, so the centre is {0,1}^primes and automorphisms permute its atoms 1_p. The sizes 2p+4 differ, so each is fixed. The set {a_i} is fixed because these are the atoms other than the meet of the coatoms.
- **Non-definability.** With one marked a_1 and k rounds, at most k elements of a type are in use before any move, so p,q > k is enough. Order and equality in a product are coordinatewise, so strategies combine, including over the infinite factor R. Swapping coordinates turns (a_1,0,0) in L_q x L_p x R into (0,a_1,0) in L_p x L_q x R. One element is normal, the other is not, so no formula of rank k works. A and B infinite supplies the primes for every k.
- **Match with Lean.** G is countable, so it lives in `Type`; definability is parameter-free in the order language, as in the argument.

## Recomputed with my own code
`work/q02/scratch/verify/k1_20_correctness.py`:
- p = 3, 5, 7, both groups: 10, 14, 18 subgroups, each lattice isomorphic to the abstract L_p; 0 nonnormal subgroups in the abelian group and p in the other, exactly the predicted atoms.
- Brute-force games: (L_p,a_1) and (L_q,a_1) equivalent for (p,q)=(2,3),(3,4),(3,5) at ranks 1 and 2; (a_1,0) and (0,a_1) equivalent at rank 2 in L_3 x L_5 and L_3 x L_4.
- The abstract product L_2 x L_3 has 144 = 4*36 automorphisms, all preserving the factors and the nonnormal set.
These are finite samples; the general statement rests on the proof.

## Sources
- Read: the arXiv text 1401.0300v51 (1.20 in the open list, no comment, no entry for it found in the solved part) and the merge commit message of PR 9192. Both say what is claimed.
- Not opened: issue 1910, Schmidt's book. I ran no literature search of my own (outside this lens), so I say nothing about novelty.
