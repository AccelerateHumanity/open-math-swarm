# Referee report (correctness): Kourovka 19.12, partial claim

Verdict: NOT refuted. The full target stays open; the four partial statements hold under this check.

## Hand check
- Lean statement: N normal subset, C a class, k(N) <= k(N*C). Matches the write-up; N empty, C={1}, abelian G harmless.
- Hall reformulation: correct (both sides have k(G) vertices, N(set of D) = classes in NC).
- Lemma 1, Lemma 2 and the reduction to mu(N) <= sqrt(rho): rederived, correct (also for C^-1).
- Proposition 3: both cases rederived, correct. It assumes |C_S(x)| >= a q^r; the short claim omits this.
  It holds for bounded rank: (q-1)^r divided by the bounded index d, with r the rank of the algebraic group.
- Corollary 4: correct (k(N) < 10/9 forces N={1}).
- Theorem 5: every step rederived: S-classes of nonregular elements and their number t0, centralizer bounds
  (q-1)^2/3 and 6q^2, the bijection v -> characteristic polynomial, trace 1+rho'+mu+s in (ii), the at most d
  shared classes, and the split k(N)<=9 / >=10. Correct.

## Independent computation (own code, scratch/verify/k1912)
- `an.py` + `chk.cpp`: A_n tables built from Murnaghan-Nakayama and the splitting formula (no GAP), sampled
  orthogonality, own matching: ok for every n = 5..24, up to 804 classes, for every class C.
- `ex.g`, `exlib.g`, `red.py`, `chk.cpp`: all 150 nonabelian simple tables of the GAP library with at most 480
  classes (exactly the set in lib.out and lib2.out, all 26 sporadics included), other primes: all ok.
  The character tables are still GAP's data.
- Controls S4, A4, S5, S6, 2.A5, L2(7).2, A6.2_3, M12.2, 2.M12, 3.A6, 6.A7 fail, so the checker detects failures.
- `brute.g`: from group elements, no characters: L2(q) for q=5,7,8,9,11,13,16, A7, L3(3), M11 ok; S4, A4, S5 fail
  with the same numbers of failing classes as from the tables.
- `p3.py`: the counting bounds of Theorem 5 (i), (ii) hold by enumeration for q = 5, 7, 13.

## Remarks, not flaws
- The character bound |chi(g)/chi(1)| <= C q^(-1/2), C absolute, is real. arXiv 1707.03896 (text read, introduction)
  attributes it to D. Gluck, Character value estimates for nonsemisimple elements, J. Algebra 155 (1993) 221-237.
  Cite that one; the 1996 Crelle paper named in the write-up was opened by neither the author nor this referee.
- PSL2(q), PSL3(q) are for q >= an uncomputed q0 only.

## Not opened
Gluck's papers; the Kourovka Notebook PDF; Zenodo, Palomar, Semantic Scholar. GitHub issues/PRs not searched
(outside this lens). A web search (extracts only) showed no resolution.
