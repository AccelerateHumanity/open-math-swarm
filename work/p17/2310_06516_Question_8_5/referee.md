# Referee report: Question 8.5 of arXiv:2310.06516

**Verdict: not refuted.** No mathematical flaw found. The Lean file is a draft with eight `sorry`s, so there is no formal proof.

- **Statement.** Compared with the text of arXiv v2: it matches, including the definition of domination and the remark that the
  PSp(2n,q), POmega(2n+1,q) pairs (q odd, n >= 3) are not known.
- **(A).** Re-derived by hand: the class of g with g^2 = -1, the images under g -> -g, the criterion for an involution to lie in Omega
  (square discriminant = plus type for q = 1 mod 4), the stabiliser order, the exponent n^2+n-t(t-1), the bound on the products and
  k >= 2 for the leading terms. The final polynomial identity was expanded with sympy. The exact counts confirm the inequality
  for 3 <= n <= 14 and q in {5,9,13,17,25,29,37,41,49,81,125}.
- **(B).** Re-derived by hand: the element of order p^n+p, the spinor lemma, bound (1), and every case j = 0, j = 1, j >= 2 with r = 0, 1, >= 2.
  The only critical case (r = 1, d = n-1, u regular on a 3-space) is excluded correctly by the spinor lemma.
- **Data.** Own GAP script (`referee/tab.g`) reproduces equal orders, 153969376 > 138345376, largest orders 130 and 78, and the
  comparison signs for PSp(6,3), PSp(8,3) and their partners. Own matrix code (`referee/chk.py`) finds an element of order 130 in PSp(6,5);
  in random products of 8 reflections of F_5^7, order 130 occurs outside Omega(7,5) only, and the largest order seen in Omega is 78.
  Random sampling is a consistency check, not a proof of the maximum; the table and the proof give that.
- **Prior art.** No earlier answer found in five web searches or in the texts of 2411.10797, 2610.24950, 2611.37698, 2612.06488 and
  2602.19340 (searched by keyword, not read in full). NOT searched: Zenodo, the Palomar registry, citation lists (blocked), and most GitHub
  content searches (rate limited). The journal version (EJC 32(2) P2.9) was seen only as a search extract. Novelty is therefore unsure.

Minor: Zassenhaus and Taylor are cited from memory; both facts used are standard.

Further support for (B): Lemmas 2.1(3) and 2.2 of arXiv:2611.37698 (quoted there from an earlier spectrum description) list
p(q^(n-1)+1) as an element order of PSp(2n,q) but only its half for Omega(2n+1,q), in agreement with the write-up.
