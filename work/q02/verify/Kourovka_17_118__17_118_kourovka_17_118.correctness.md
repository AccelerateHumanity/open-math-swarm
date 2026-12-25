# Referee report (correctness): Kourovka 17.118, partial claim

**Verdict: not refuted.** The four stated results hold; the write-up correctly says the Lean target is not settled.

## Checked by hand
- Statement: f is arbitrary, so the Lean statement splits into one boundedness question per prime. Correct.
- Part 1, upper bound: the intersection K of all e-hyperplanes is characteristic of index p^rank <= p^d(p). Correct.
- Part 1, lower bound: the normalisation g = y_1...y_d works; R is normal; P is a finite p-group (w^p lies in every M_i,
  so w^(p^2) is in R); P maps to G with x_1...x_d -> g; the diagonal and permutation maps induce automorphisms; for odd p the
  coordinate characters are distinct, so a characteristic subgroup of exponent p lies in Phi(P). Correct.
- Part 2: the covering lemma, injectivity of j, and index p^(m-1) of the line's preimage in P are correct. m = h+2 gives
  d <= (h+1)(p-1).
- Part 3: (ae)^p = (e-1)^(p-1) a = -a(0) t_1...t_r X_1...X_r; the p homomorphisms are independent. Correct.
- Part 4, p = 2: the proof that |P:H_2(P)| <= 2 is complete, and D_8 gives the value 4. Correct.
- Part 4, p = 3: follows from Straus-Szekeres. The alternative d(3) <= 6 argument is sketched but standard (the collected
  product may need inverses of cubes, which is harmless).

## Checked by computation (own code, work/q02/scratch/verify/)
- `k17118_corr.py`: covering lemma for (p,m) = (2,3),(2,5),(3,3),(3,5),(5,3),(5,4),(7,3); p-th power formula of part 3 for all
  elements with p = 2, 3 and random elements with p = 5, 7. All pass.
- `k17118_P.g` (GAP built-in p-quotient): the group P of part 1, imposing a random sample of the relators w^p, w in M_i.
  p=2,d=2: order 2^3, g of order 4. p=3,d=2: order 3^6, g of order 9, least index of a characteristic subgroup of
  exponent 3 is 9 = 3^2, as claimed. p=3,d=3: order 3^8, g of order 9. In 300 random kernel elements each, all p-th powers are 1.
- **Sharper than the claim:** for p=3, d=4 the quotient has order 3^14 at class bound 4 and also 6, so it is the
  largest finite 3-quotient, and x_1x_2x_3x_4 has order 3 in it. Every relator used is valid in any group with 4 independent
  e-hyperplanes, so no such group fails to have exponent 3. Hence d(3) = 3 and the least f(3) is 27, not 81, and p = 3 no longer
  needs Straus-Szekeres. This rests on one GAP computation, not a written proof.

## Corrections needed (neither affects a proof)
- "The same boundedness question appears in Kourovka 21.1(b)" is inaccurate. 21.1(b) *assumes* a bound k_n on |G:H_n(G)| and asks
  whether c_n < 1 follows; the "open even when n >= 5 is prime" there refers to that implication. The openness of the bound itself is
  supported by arXiv 2012.13886, Remark 1.5, whose wording was confirmed.
- "27 or 81" can be replaced by 27, citing the computation.

## Sources
Opened: the local text of arXiv 2012.13886 and of the Kourovka Notebook (17.118, 21.1). Not opened: Straus-Szekeres 1958 (search extracts
of later papers confirm the p = 3 result), Khukhro's papers and book, Zenodo, Palomar. No Lean check. One search found no earlier
resolution of 17.118; novelty was not assessed further.
