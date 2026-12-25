# Kourovka 1.20, variants.classes: correctness check

Verdict: **not refuted**. The partial claims hold. The target stays open: nothing here supplies `answer`, and the claim says so.
AI-generated check.

## Part 1 (bounded number of subgroups)
- Read `lean/Kourovka_1_20/partial_finite.lean` in full. `ProjInv` is the stated condition: all G, K in C, all order isomorphisms, normal goes to normal.
  `projInv_of_uniform` has no hypothesis on C. `uniform_iff` assumes each member has a finite subgroup lattice with at most n elements. This matches the prose.
- Recompiled it with `leancheck.py --probe`: exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry` in the file.
- The hand proof (finite disjunction of diagram formulas over pointed posets of size at most n) is right. It is a routine fact.

## Part 2 (the bound cannot be dropped)
Each step was re-derived:
- Both groups have regular p-th power map with image Phi of order p, so there are p+1 subgroups of order p and p+1 of order p^2, with the stated covers; 2p+4 in total.
- In the nonabelian group a normal subgroup of order p is central, so exactly a_1..a_p are nonnormal.
- {a_i} = atoms other than the meet of the coatoms, so normality is definable in each member.
- Sizes 2p+4 differ, and A, B are disjoint, so isomorphisms between members stay within one prime and one group type, and they preserve {a_i}.
- Game: order depends only on type and equality; the types a and c have p elements. After a_1 is fixed, p-1 >= k others remain when p > k, so Duplicator survives k rounds.
  A uniform formula of rank k would then agree on a_1 in A_p (normal) and a_1 in M_q (not normal): contradiction.
The class is a legitimate `C` in the Lean statement (groups in `Type`; the formulas have equality and <= only, as in the proof).

## Independent computation
`scratch/verify/k1_20_classes_corr.py` (own code, the claimant's script not used):
- all subgroups built from explicit multiplication for p = 3, 5, 7, 11, both groups: 2p+4 subgroups, nonnormal ones none / exactly the p atoms a_i, order determined by type;
- exact game solver on the actual lattices, distinguished element a_1 or 0: Duplicator wins (3,5) at 2 rounds, (5,7) at 2 and 3 rounds, in the abelian/nonabelian pairings tried.

## Limits
- Part 2 is not formalized; it was checked by hand and for the small primes above only.
- Novelty was not checked (other lens). Problem 1.20 is listed in arXiv 1401.0300v51 without a solution (read in the text copy). The description of PR 9192 was read from the merge commit.
- Not opened: Zenodo, the Palomar registry, Schmidt's book.
