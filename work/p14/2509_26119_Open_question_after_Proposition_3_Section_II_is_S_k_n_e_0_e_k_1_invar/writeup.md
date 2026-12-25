# Permutation invariance of S_k(n;(e_0,...,e_{k-1})) fails (arXiv:2509.26119, question after Prop. 3)

**Source.** B. Dollma, O. Elishco, E. Yaakobi, *Coding for Ordered Composite DNA Sequences*,
arXiv:2509.26119 (v3), Section II, the question after Proposition 3:
is S_k(n;(e_0,...,e_{k-1})) = S_k(n;(e_{π(0)},...,e_{π(k-1)})) for every permutation π?
The paper proves this for reversal (Prop. 3) and for unit vectors (Prop. 4). It says the general
case is open and that there is "no clear reason to expect the equality to hold in full generality".

**Verdict: no.** S_3(4;(1,1,0)) = 28 but S_3(4;(1,0,1)) = 26. Lean has checked this
(`solution.lean`, checker id `own_arXiv_2509_26119_Open_question_after_Pr_c698e14c`, mode disproof).

## Definitions (as in the paper, binary case)

A word s ∈ {0,...,k}^n is decomposed into rows s_0,...,s_{k-1} ∈ {0,1}^n. The letter i becomes the
column 0^{k-i}1^i, so s_j[t] = 1 iff s[t] ≥ k-j. A code C is an (e_0,...,e_{k-1})-CECC (Def. 1) if
the sent codeword is determined whenever channel j makes at most e_j substitutions in row j. As
usual, this holds iff for all distinct x,y ∈ C there is a j with d_H(x_j,y_j) > 2e_j. (If every
d_H(x_j,y_j) ≤ 2e_j, a common output exists: take a word halfway between x_j and y_j in each row.
The converse follows from the triangle inequality.) S_k(n;e) is the largest size of such a code.
The Lean file uses the decoding definition itself, not the distance criterion.

For k = 3 the rows are: row 0 = [s ≥ 3], row 1 = [s ≥ 2], row 2 = [s ≥ 1].

## Theorem 1. S_3(4;(1,1,0)) ≥ 28

The following 28 words pairwise satisfy d_H(x_0,y_0) ≥ 3, or d_H(x_1,y_1) ≥ 3, or x_2 ≠ y_2:

0000 0001 0010 0011 0100 0101 0110 0121 0212 0333 1000 1001 1010 1011 1101 1110
1123 1331 2032 2302 2313 2320 3023 3132 3203 3211 3230 3300

Lean checks this by kernel `decide` (lemma `code28_sep`). The value 28 also follows from the fibre
formula below: 1 + 4·1 + 6·1 + 4·3 + 1·5 = 28. CP-SAT proves 28 optimal, and by Prop. 3 the same
holds for (0,1,1).

## Theorem 2. S_3(4;(1,0,1)) ≤ 26

Hand proof, which is also the Lean proof. Let C be a (1,0,1)-CECC. Group the codewords by their
middle row m = x_1 ∈ {0,1}^4. Row 1 has budget 0, so codewords with different middle rows never
conflict. Two distinct codewords with the same middle row need d_H ≥ 3 in row 0 or in row 2.

Within a fibre, let a = |m|. Where m = 1 the letter is 2 or 3, which changes only row 0. Where m = 0
the letter is 0 or 1, which changes only row 2. So a codeword in the fibre is a pair (u,v) with
u ∈ {0,1}^a and v ∈ {0,1}^{4-a}, and two distinct pairs must satisfy d(u,u') ≥ 3 or d(v,v') ≥ 3.

- If a = 2, both blocks have length 2, so no pair is far apart. The fibre has at most 1 codeword (6 such m).
- If a ∈ {0,1,3,4}, only a block of length 3 or 4 can separate two codewords. A binary code of length
  at most 4 with minimum distance 3 has at most 2 words. The fibre has at most 2 codewords (10 such m).

Total: 6·1 + 10·2 = 26. CP-SAT finds a code of size 26, so S_3(4;(1,0,1)) = 26.

Since (1,0,1) is (1,1,0) with the last two entries swapped, the permutation π = (1 2) breaks
invariance. The same fibre argument gives exact formulas:

- S_3(n;(e,e,0)) = Σ_w C(n,w) S_2(w;(e,e)), grouping by row 2 (letters 1,2,3 on its support).
- S_3(n;(e,0,e)) = Σ_m C(n,m) α(G_m ⊠ G_{n-m}), grouping by row 1. Here G_m is the graph on
  {0,1}^m with edges at distance ≤ 2e, and ⊠ is the strong product.

## Theorem 3 (k = 3, every length n ≥ 4)

For every n ≥ 4 there is an e ≥ 1 with S_3(n;(e,e,0)) > S_3(n;(e,0,e)).

*Proof for 2e+2+⌊e/2⌋ ≤ n ≤ 3e+1.*

Five-word code. Let f = 00212 and let b_0,...,b_4 be its cyclic shifts 00212, 02120, 21200, 12002,
20021 (letters 0,1,2 map to (row A,row B) = (0,0),(0,1),(1,1)). Within one period of 5, every pair of
shifts differs in at least 4 positions in row A or in row B (checked directly). Let t = ⌊e/2⌋+1,
let w = 2e+2+⌊e/2⌋, and truncate b_i^t to length w. This removes 5t-w columns: 3 if e is even, 1 if
e is odd. The pairwise distance in the better row is then at least 4t-3 = 2e+1 (e even) or
4t-1 = 2e+1 (e odd). So S_2(w;(e,e)) ≥ 5. Appending zeros keeps the code valid, so S_2(w;(e,e)) ≥ 5
for all w ≥ 2e+2+⌊e/2⌋. Also S_2(w;(e,e)) ≥ 3 for w ≥ 2e+1, using 0^w, 1^w, 2^w.

Upper side. Since n ≤ 3e+1 ≤ 4e, min(m,n-m) ≤ 2e, so G_min is complete. Hence
α(G_m ⊠ G_{n-m}) ≤ A_2(max(m,n-m), 2e+1). This is 1 if max ≤ 2e, and 2 if 2e < max ≤ 3e+1
(Plotkin). So α ≤ 1 + [m > 2e] + [n-m > 2e].

Comparison. By the symmetry m ↔ n-m,

S_3(n;(e,0,e)) ≤ Σ_w C(n,w)(1 + 2[w > 2e])
 < Σ_w C(n,w)(1 + 2[w > 2e] + 2[w ≥ 2e+2+⌊e/2⌋]) ≤ S_3(n;(e,e,0)).

The inequality is strict because n ≥ 2e+2+⌊e/2⌋. ∎

These ranges cover every n ≥ 4 except n = 5, 6, 8, 11. Those use explicit codes and Plotkin values
(see `verify.py`):

| n | e | lower bound for (e,e,0) | upper bound for (e,0,e) |
|---|---|---|---|
| 4 | 1 | 28 | 26 |
| 5 | 1 | 79 | 68 |
| 6 | 1 | 224 | 204 |
| 7 | 1 | 613 | 592 |
| 8 | 2 | 460 | 446 |
| 11 | 3 | 3306 | 3176 |

For n = 5 and 6 these use an explicit 8-word (1,1)-code of length 5 and a 19-word one of length 6
(both checked pairwise), and the bound α(G_3 ⊠ H) ≤ 2α(H). That bound holds because G_3 is covered
by two cliques: weight ≤ 1 and weight ≥ 2.

**Positive side.** For n ≤ 2, the rows with e_j ≥ 1 can never separate two words (distance ≤ 2 ≤ 2e_j).
So S_k depends only on the set of rows with e_j = 0, and it equals (z+1)^n, where z is the number of
such rows. The value does not depend on the positions of those rows, so invariance holds for all k
when n ≤ 2. For n = 3, invariance was checked by computer for all k ≤ 3 and all e ∈ {0,1,2}^k, using
the formula (z+1)^3 + #{j : e_j = 1}. There is no proof for general k.

## Remaining uncertainty and caveats

- The paper informally assumes "e_i ≪ n". Our counterexample has n = 4. With the fixed tuple
  (1,1,0) vs (1,0,1), invariance fails for n = 4,5,6,7 (table above). Whether it fails for fixed e
  and all large n is not proved. In Theorem 3, e grows with n. The question as printed has no
  restriction on n, and S_k(n;e) is defined for every n, so the disproof answers it as stated.
- The exact optimal values 28 and 26 and the n ≤ 3 table come from CP-SAT runs. The Lean proof does
  not need them: it proves 28 ≤ S_3(4;(1,1,0)) and S_3(4;(1,0,1)) ≤ 26 directly.

## Files

- `solution.lean`: Lean 4 / Mathlib proof of `¬ Statement`, PASS
  `own_arXiv_2509_26119_Open_question_after_Pr_c698e14c`.
- `verify.py`: exact values for small cases (CP-SAT), Proposition A, the five-word codes for e ≤ 60,
  coverage of n, and the exceptional lengths.

## References

- B. Dollma, O. Elishco, E. Yaakobi, arXiv:2509.26119 (v3), Props. 3, 4 and the question after Prop. 3.
- Ye, Li, Lan, Ge, *Bounds and Constructions of Codes for Ordered Composite DNA Sequences*,
  arXiv:2602.16406. It proves related equivalences (reversal, unit vectors, scaling) but does not
  settle this question.
- Prior-art search: prior.py found no hits. Its GitHub queries were rate-limited, and Zenodo,
  Semantic Scholar and Palomar were blocked. Web search found nothing beyond the two papers above.
