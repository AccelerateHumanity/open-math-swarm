> **Correction after refereeing.** The remark below that Darmon-Merel makes Bennett-Skinner unnecessary is false
> (5^3 + (-3)^3 = 2*7^2); Bennett-Skinner is needed for odd n. The result is probably already known (perfect powers among
> associated Pell numbers); see referee.md. Do not present it as new.

# Qi–Stokes, arXiv:2408.03836, Remark 2.11: no odd prime powers p^r (r ≥ 2) among the G_n

## Source and exact statement
P. Qi and M. Stokes, *On the Non p-Rationality and Iwasawa Invariants of Certain Real Quadratic Fields*, arXiv:2408.03836v1, Remark 2.11:

> Define G_n, F_n ∈ Z by (1+√2)^n = G_n + F_n √2, so G_{n+2} = 2G_{n+1} + G_n with G_1 = 1, G_2 = 3. "We conjecture that G_n = p^r has no solution (n, p, r) with p > 2 and r ≥ 2."

Here p is a prime (Lemma 5.3 and the surrounding text say "odd prime"). The brief is accurate. The sequence is G_0, G_1, ... = 1, 1, 3, 7, 17, 41, 99, 239, ... (OEIS A001333). Negative n add nothing new, since G_{-n} = (-1)^n G_n. The paper proves that for a fixed p there is at most one solution (Lemma 5.3), and that any solution has n equal to an odd prime (from the proof of Lemma 2.8). It also notes that finiteness follows from Pethő and Shorey–Stewart.

## Verdict
**The conjecture is true, given two published theorems:** Lebesgue (1850) and the Bennett–Skinner (2004) theorem on x^m + y^m = 2z^2, which extends Darmon–Merel (1997).

- The even-n half uses only Lebesgue's classical theorem plus an elementary argument.
- The odd-n half uses the modular-method theorem.

I do not know of any paper that states this consequence for the sequence G_n. The argument is short and complete, provided the cited theorems are correct as quoted.

**Caveat on the citation.** I could not open the Bennett–Skinner or Darmon–Merel papers. I saw only search extracts. These quote Bennett–Skinner's theorem for x^n + y^n = Cz^2 with n ≥ 4 and C ∈ {1,2,3,5,6,10,11,13,17}, its list of exceptions, and the attribution of the case ABC = 2 to Darmon–Merel. Someone should check the exact hypotheses in the original papers.

## Proof
Expanding (1+√2)^n(1-√2)^n = (-1)^n gives

  (*) G_n^2 − 2F_n^2 = (−1)^n.

Every G_n is odd (by induction). Suppose G_n = y := p^r with p an odd prime and r ≥ 2. Then y ≥ 9, so n ≥ 2.

**Case n even.** Here y^2 − 1 = 2F^2 with F = F_n.

1. Since y is odd, 8 divides y^2 − 1, so F is even. Write F = 2f with f ≥ 1.
2. Put A = (y−1)/2 and B = (y+1)/2. These are consecutive positive integers, hence coprime, and AB = 2f^2.
3. Exactly one of A, B is even. That one equals 2c^2 and the other is a square, with c ≥ 1.
4. This gives two cases: y = 2B − 1 = 4c^2 − 1, or y = 2A + 1 = 4c^2 + 1.
   - **y = 4c^2 − 1 = (2c−1)(2c+1).** The two factors are odd and differ by 2, so they are coprime. Both divide p^r, so the smaller one is 1. Then c = 1 and y = 3, which contradicts y ≥ 9. (This step is elementary.)
   - **y = 4c^2 + 1, i.e. p^r = (2c)^2 + 1 with r ≥ 2.** Lebesgue's theorem says x^m = z^2 + 1 has no solution in integers with m ≥ 2 and z ≠ 0. So this case is impossible.

**Case n odd.** Here p^{2r} + 1 = 2F^2 with F ≠ 0. This is a solution of

  x^m + y^m = 2z^2,  with m = 2r ≥ 4, x = p, y = 1, z = F.

The integers x, y, z are nonzero and coprime, and |xy| = p ≥ 3.

- Bennett–Skinner's Theorem (Canad. J. Math. 56 (2004), Thm. 1.2 as quoted) says that for n ≥ 4 and C = 2, the equation x^n + y^n = Cz^2 has no such solution except the listed exceptions.
- The listed exceptions with C = 2 are (n,x,y,z) = (5,3,−1,±11) and (4,1,−1,±1). Neither has an even exponent with |x| ≥ 3, so neither matches our solution. Contradiction.

Elementary alternative when r is even: put X = p^{r/2}. Then X^4 + 1 = 2F^2. With w = (X^4 − 1)/2 this gives F^4 − X^4 = w^2. Fermat's theorem that a^4 − b^4 = c^2 has only trivial solutions then forces w = 0, i.e. X = 1, which is impossible. Odd r ≥ 3 genuinely needs the modular method, or Darmon–Merel for prime exponents together with the small exponents 3 and 5.

So G_n = p^r has no solution, and the conjecture holds. ∎

The same argument shows more: G_n is never a perfect power > 1. In the even case use Lebesgue together with Catalan/Ko Chao for x^k = z^2 − 1. In the odd case use the same theorem with x = X.

## Computation
`check.py` (in this folder) does three things:
- It verifies (*) and the parity facts for n ≤ 3000.
- It confirms that no G_n with 1 < G_n and n ≤ 3000 is a perfect power.
- It checks the even-n reduction G_n = 4c^2 ± 1 for n < 200.

## Lean
`draft.lean` compiles and contains:
- the faithful statement `Statement` (for all n, p, r with p prime, p ≠ 2, r ≥ 2: G n ≠ p^r);
- the proved norm identity (*);
- the proved odd-n reduction p^{2r} + 1 = 2F_n^2.

The main theorem is left as `sorry`, because Lebesgue's theorem and the Bennett–Skinner/Darmon–Merel theorem are not in Mathlib. Nothing was submitted.

## References
- V.-A. Lebesgue, Sur l'impossibilité, en nombres entiers, de l'équation x^m = y^2 + 1, Nouv. Ann. Math. 9 (1850), 178–181.
- H. Darmon, L. Merel, Winding quotients and some variants of Fermat's Last Theorem, J. reine angew. Math. 490 (1997), 81–100.
- M. A. Bennett, C. M. Skinner, Ternary Diophantine equations via Galois representations and modular forms, Canad. J. Math. 56 (2004), 23–54. (Known only from search extracts.)
- The prior-art search (prior.py and web) found no statement that this conjecture is settled. Zenodo, Semantic Scholar and Palomar could not be reached from this machine. Cohn's "Perfect Pell powers" (Glasgow Math. J. 38, 1996) could not be opened.

## Lean formalization attempt (second pass)
- The statement in `draft.lean` was compared again with the paper text of Remark 2.11 ("G_n = p^r has no solution (n, p, r) with p > 2 and r >= 2", p prime as in the surrounding text). It matches. The draft compiles with exactly one `sorry`, in the main theorem.
- Re-checking the argument found no gap. A simplification of the odd-n case: if r has an odd prime factor q, put X = p^(2r/q); then X^q + 1^q = 2F^2 with X >= 3, which Darmon–Merel (x^n + y^n = 2z^2 has no primitive solutions with |xy| > 1 for n >= 3) excludes directly. If r is a power of 2 (r >= 2), the Fermat quartic argument above applies. So Bennett–Skinner is not needed, only Darmon–Merel (still not opened here; the statement is recalled, not reread).
- No checker-accepted proof is possible with current Mathlib: the case of odd r >= 3 in odd n needs the modular method (Darmon–Merel), and the even-n case needs Lebesgue's theorem, neither of which is in Mathlib. Nothing was submitted to the checker.
