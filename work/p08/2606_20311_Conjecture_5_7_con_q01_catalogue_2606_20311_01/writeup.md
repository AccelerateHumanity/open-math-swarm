# arXiv:2606.20311, Conjecture 5.7 (Q_01): proved, checked in Lean

**Source.** E. Fiore, G. D. Nasr, C. Stone, *Dice Relabeling Using Square-Sided Dice*, arXiv:2606.20311 (June 2026), Section 5, Conjecture 5.7.

**Statement.** Let p and q be distinct primes and set
Q_01(x) = x · Φ_q(x)^2 · Φ_{p^2 q}(x), where Φ_d is the d-th cyclotomic polynomial.
Then Q_01 has nonnegative coefficients if and only if p = 2 and q ≡ 1 (mod 4).

The paper proves the case p = 2 (Theorem 5.8) and gives numerical evidence for odd p. The brief matched the paper.

**Verdict.** The conjecture is true. Below is a complete proof that covers all cases, p = 2 included. The Lean checker accepted a formal proof: id `own_arXiv_2606_20311_Conjecture_5_7_8cc62184`, file `solution.lean`, axioms propext, Classical.choice, Quot.sound only.

## Proof

**1. Product formula.** Because Φ_q(x)(x − 1) = x^q − 1 and Φ_{p^2 q}(x) = Φ_{pq}(x^p), we get
Φ_{p^2 q}(x)(x^{p^2} − 1)(x^{pq} − 1) = (x^{p^2 q} − 1)(x^p − 1).
Write A = Q_01/x = Φ_q^2 Φ_{p^2 q}. Then
A · (1−x)^2 (1−x^{p^2}) (1−x^{pq}) = (1−x^q)^2 (1−x^p) (1−x^{p^2 q}).

**2. The series H.** Define H(n) = p·⌊n/p^2⌋ + min(n mod p^2 + 1, p). Let G(n) = min(n+1, p), the coefficients of (1−x^p)/(1−x)^2. One has H(n) − H(n−p^2) = G(n), so in Z[[x]]
Σ H(n) x^n · (1−x)^2 (1−x^{p^2}) = 1 − x^p.
Cancel the nonzero factor (1−x)^2(1−x^{p^2}) in the domain Z[[x]]:
A · (1 − x^{pq}) = (1−x^q)^2 (1 − x^{p^2 q}) · Σ H(n) x^n.        (*)

**3. Coefficients below degree pq.** For 0 ≤ k < pq, with H(n) = 0 for n < 0,
[x^k] A = c(k) := H(k) − 2H(k−q) + H(k−2q).

**4. p odd: an explicit negative coefficient.** Write p = 2m + 1 with m ≥ 1. Note that H(n) = min(n+1, p) for n < p^2.

* (B) 2q < p. Take k = p, which is less than pq. Then c = p − 2(p−q+1) + (p−2q+1) = −1.
* (A) 2q > p and q + m < p^2. Take k = q + m. We have q ≤ k < 2q because m < q, and k < pq. Then c = min(q+m+1, p) − 2(m+1) = p − 2m − 2 = −1.
* (C) q + m ≥ p^2. First, 2q + p^2 ≤ pq. For p = 3 this holds because q ≥ 8 and q is prime, so q ≥ 11. For p ≥ 5 it follows from q ≥ p^2 − m.
  Write q = p^2 a + t with 0 ≤ t < p^2. Here t ≠ 0, because p ∤ q. Then use H(p^2 a' + b) = p a' + min(b+1, p) for b < p^2:
  * t < p: take k = q + p^2 a + (p−1). Then c(k) = (2pa + p) − 2(pa + p) + (p − t) = −t < 0.
  * t ≥ p and t + p − 1 < p^2: take k = q + p^2(a+1) + (p−1). Then c(k) = (2pa + 2p) − 2(pa + 2p) + p = −p < 0.
  * t + p − 1 ≥ p^2: take the same k. Then c(k) = (2pa + 3p + t − p^2) − 2(pa + 2p) + p = t − p^2 < 0.

  In every subcase 2q ≤ k < 2q + p^2 ≤ pq, so step 3 applies.

So for odd p the coefficient of x^{k+1} in Q_01 is negative.

**5. p = 2.** Here 1 − x^{4q} = (1 − x^{2q})(1 + x^{2q}), so (*) gives
A = (1−x^q)^2 (1+x^{2q}) Σ H(n) x^n, with H(n) = 2⌊n/4⌋ + min(n mod 4 + 1, 2). Hence for all k
[x^k]A = H(k) − 2H(k−q) + 2H(k−2q) − 2H(k−3q) + H(k−4q).
This is a Presburger expression in k and q.
* If q ≡ 1 (mod 4), the expression is ≥ 0 for every k. In Lean, `omega` checks this after splitting cases; by hand it is a finite residue check.
* If q ≡ 3 (mod 4), write q = 4j + 3. At k = 2q − 2 the value is (4j+3) − 2(2j+2) = −1, as in the paper.

Also [x^0]Q_01 = 0.

This reproves Theorem 5.8 independently, so the result does not depend on the paper's proof.

## Verification
* `check_small.py` computes every coefficient for all prime pairs p < 48, q < 80 with p ≠ q. The conjecture holds in all cases.
* `solution.lean` contains the full formal proof, accepted by the checker (PASS, id above). `Statement` is word for word the paper's statement: for all primes p ≠ q, all coefficients of x·Φ_q^2·Φ_{p^2 q} in Z[x] are ≥ 0 if and only if p = 2 and q % 4 = 1.

## Prior art and uncertainty
* prior.py found nothing in the trackers, Open Math Agents or the local arXiv copy.
* Web searches found no solution.
* The GitHub issue/code search was blocked by rate limits; one code search returned 4 unexamined hits for the arXiv number. Zenodo, Palomar and Semantic Scholar could not be reached.
* So an independent solution posted elsewhere cannot be excluded. The mathematics itself is machine-checked.
