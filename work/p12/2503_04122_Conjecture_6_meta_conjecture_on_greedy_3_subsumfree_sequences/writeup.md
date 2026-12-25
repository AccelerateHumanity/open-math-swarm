# Conjecture 6 of arXiv:2503.04122: the greedy 3-subsumfree sequences S_{1,g,g+d}

**Source.** W. Bosma, R. Bruin, R. Fokkink, J. Grube, A. Reuijl, T. Tromp, *Using Walnut to solve problems from the OEIS*, arXiv:2503.04122v1, Conjecture 6 (p. 13).

**Verdict: already solved by others. This folder claims no new result.** The conjecture, with the misprint `z > g+d` corrected to `z >= g+d`, is Theorem 19 of D. van Berkel and W. Bosma, *On t-sumfree sequences*, arXiv:2609.16843. We found this only after writing the proof below, which was obtained without knowledge of it and is kept as an independent check. It is accepted in Lean (`solution.lean`, id `own_arXiv_2503_04122_Conjecture_6_misprint_f655baf9`), but it is not the first Lean proof either (see Prior art).

## Statement

S_{x,y,z} starts x < y < z, and each later term is the least integer exceeding the previous term that is not a sum of three distinct earlier terms.

**Printed.** For d >= 2 and g >= d+1: z ∈ S_{1,g,g+d} iff z ∈ {1, g, 2g+d-1, 2g+d}, or z **>** g+d and z mod (5g+2d) ∈ {g+d-2, ..., 2g+d-2}. In particular, after the first g+3 entries the sequence modulo 5g+2d is periodic with period g+1.

**Misprint.** The third starting value z = g+d is in the sequence. It is none of 1, g, 2g+d-1, 2g+d, and it is not > g+d, so the printed equivalence fails there for every admissible (d,g). The authors' Walnut code for S_{1,4,8} uses `z>=8`, i.e. z >= g+d, so the intended condition is clear.

**Theorem.** With `z >= g+d` in place of `z > g+d`, the conjecture holds for all d >= 2 and g >= d+1, including the periodicity statement.

## Proof

Put m = 5g+2d, B = [g+d, 2g+d], I_k = km + [g+d-2, 2g+d-2] for k >= 1, and A = {1, g} ∪ B ∪ I_1 ∪ I_2 ∪ ...

A is exactly the right-hand side of the corrected statement: for z < m the residue condition with z >= g+d gives [g+d, 2g+d-2], and 2g+d-1, 2g+d complete B. Write 2^X for the set of sums of two distinct elements of X. For an interval with at least two elements, 2^[u,v] = [2u+1, 2v-1].

**Step 1. Every n > g+d outside A is a sum of three distinct elements of A.**

Such n lies in [2g+d+1, 6g+3d-3], or in km + [2g+d-1, 6g+3d-3] with k >= 1 (note m+g+d-3 = 6g+3d-3).

Block 0:

- 1 + g + B = [2g+d+1, 3g+d+1]
- 1 + 2^B = [2g+2d+2, 4g+2d]
- g + 2^B = [3g+2d+1, 5g+2d-1]
- (2g+d) + 2^[g+d, 2g+d-1] = [4g+3d+1, 6g+3d-3]

Consecutive intervals overlap or are adjacent, because d <= g for the first two joins and d+1 <= g for the last.

Block k >= 1 (all intervals shifted by km):

- 1 + g + I_k gives [2g+d-1, 3g+d-1]
- 1 + B + I_k gives [2g+2d-1, 4g+2d-1]
- g + B + I_k gives [3g+2d-2, 5g+2d-2]
- 2^B + (km+2g+d-2) gives [4g+3d-1, 6g+3d-3]

The joins need d <= g, 1 <= g and d <= g. The summands are always distinct: 1 < g < min B, and max B < min I_k.

**Step 2. No sum of three distinct elements of A is in A.**

Write each summand from B ∪ I_1 ∪ ... as km + r, with r ∈ [g+d, 2g+d] if k = 0 and r ∈ [g+d-2, 2g+d-2] if k >= 1. The sum is then Km + s, where K is the sum of the block indices. The possible types are:

| type | s, if K = 0 | s, if K >= 1 (at least) | s (at most) |
|---|---|---|---|
| 1+g+x | >= 2g+d+1 | 2g+d-1 | 3g+d+1 |
| 1+x+y | >= 2g+2d+1 | 2g+2d-3 | 4g+2d+1 |
| g+x+y | >= 3g+2d | 3g+2d-4 | 5g+2d |
| x+y+w | >= 3g+3d | 3g+3d-6 | 6g+3d-3 |

The last upper bound: if all three terms are in B, they are distinct, so s <= (2g+d)+(2g+d-1)+(2g+d-2). If exactly two are in B, then s <= (4g+2d-1)+(2g+d-2). If at most one is in B, then s <= (2g+d)+2(2g+d-2) = 6g+3d-4.

Since d >= 2 and g >= 3, in every case 2g+d-1 <= s <= 6g+3d-3, and s >= 2g+d+1 when K = 0. So the sum exceeds every element of A in blocks up to K. It is also at most Km+m+g+d-3, hence smaller than every element of A in block K+1 or later. So it is not in A.

**Step 3. Conclusion.** S_{1,g,g+d} and A have the same elements up to g+d, namely 1, g, g+d. Let n > g+d and suppose they agree below n. The elements of A are positive, so any three-term sum equal to n uses only smaller elements. By Steps 1 and 2, n ∈ A iff n is not a sum of three distinct elements of A below n, which is exactly the greedy rule for n ∈ S_{1,g,g+d}. By induction the two sets are equal.

**Periodicity.** The first g+3 entries are 1, g and the g+1 elements of B. After them come I_1, I_2, ..., each with g+1 elements and I_{k+1} = I_k + m. So a_{n+g+1} = a_n + m for n > g+3. The g+1 residues in a block are distinct, so g+1 is the least period. (Leastness is not part of the Lean statement.) ∎

## Verification

- `solution.lean`: `Swarm.Statement` contains existence of the sequence, the characterization for every sequence satisfying the greedy rule, and the periodicity congruence. `Swarm.printed_version_fails` proves that the literal `z > g+d` version fails for every admissible (d,g). Axioms: propext, Classical.choice, Quot.sound.
- `check.py`: direct computation of the greedy sequence for 1131 pairs, d = 2..30, g ∈ [d+1, 3d+5] ∪ {5d, 10d}, up to 8(5g+2d). The corrected form agrees everywhere, and the printed form differs exactly at z = g+d.

## Prior art

- **D. van Berkel, W. Bosma**, *On t-sumfree sequences*, arXiv:2609.16843, Theorem 19 (read in v2, 11 Nov 2026; v1 was not read). It has the same hypotheses d >= 2, g >= d+1, the same characterization with `z >= g+d`, and the same periodicity clause. Theorem 20 there treats the wider family S_{f,g,g+d}. Bosma is an author of the source paper.
- **A. Hingston**, GitHub `hingstona/peanut`, `research/attacks/ATTACK-4.md`, commit dated 17 Aug 2026: claims a proof by Presburger sentences uniform in (g,d) and one by hand. We read only the opening sections and did not check the proofs.
- **N. Patel**, GitHub `thatnealpatel/proofs`, `Proofs/Combinatorics/GreedySubsumfreeMetaConjecture.lean`, first commit found 21 Oct 2026: Lean theorems `conj_17`, `conj_17_seq` and `printed_conj_17_false`, extended to 2 <= d <= g with g >= 3. The file has no sorry or axiom declaration; we did not compile it.
- **O. Shtrezi**, arXiv:2606.17447: the case d = 1 (Conjecture 5 of the source), whose interval-sumset method is used above.

The statement is Conjecture 17 in the journal version (J. Integer Seq. 28 (2025), Article 25.3.8). According to Hingston's notes the journal prints `z >= g+d`; we did not open the journal version ourselves.
