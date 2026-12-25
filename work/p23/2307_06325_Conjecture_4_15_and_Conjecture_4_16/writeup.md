# Fang–Fernando–Wu, Conjectures 4.15 and 4.16 (arXiv:2307.06325): disproved

## Source
J. Fang, N. Fernando, H. Wu, *Reversed Dickson polynomials*, arXiv:2307.06325 (v1), §4.3; Involve 18(2), 2025.
I read the arXiv v1 text. I did not check the published Involve version.

## Statement
Let $E_n(1,x)\in\mathbb F_p[x]$ be given by $E_0=E_1=1$ and $E_n=E_{n-1}-xE_{n-2}$. Equivalently, $E_n(1,x)=\sum_{i\le n/2}\binom{n-i}{i}(-x)^i$. Let $E_n'$ be its derivative in $x$.
- **Conj. 4.15.** If $p>3$ is a prime that is not a Mersenne prime, then $\{E'_n(1,1/4)\}_{n\ge1}$ has period $p(p-1)$.
- **Conj. 4.16.** If $p>3$ is a Mersenne prime, then this sequence has period $p(p-1)/2$.

The paper's own data treat "period" as the least period: for $p=7$ it says "period 21", although 42 is also a period. Also, the split into Mersenne and non-Mersenne primes only makes sense for least periods. Read with "a period", both conjectures are true (see the Remark below).

## Verdict
Both conjectures are false. The least period is $p\cdot\operatorname{ord}_p(2)$ for every prime $p>3$.
- Counterexample to 4.15: $p=17$ has least period $136$, not $272$.
- Counterexample to 4.16: $p=31=2^5-1$ has least period $155$, not $465$.

## Theorem and proof
**Closed form.** For every $n\ge0$, over $\mathbb Z[1/2]$:
$$E_n(1,\tfrac14)=\frac{n+1}{2^n},\qquad E'_n(1,\tfrac14)=-\frac{2}{3}\cdot\frac{(n-1)n(n+1)}{2^n}.$$
The value $-\frac23(n-1)n(n+1)=-4\binom{n+1}{3}$ is an integer.

*Proof.*
1. Differentiating the recurrence gives $E'_n=E'_{n-1}-E_{n-2}-xE'_{n-2}$, with $E'_0=E'_1=0$.
2. The formula for $E_n(1,1/4)$ follows by induction and is also [7, Eq. 2.6] of the paper.
3. Put $G_n=2^nE'_n(1,1/4)$. Then $G_n-2G_{n-1}+G_{n-2}=-4(n-1)$, with $G_0=G_1=0$.
4. The function $f(n)=n^3-n$ satisfies $f(n)-2f(n-1)+f(n-2)=6(n-1)$, and $f(0)=f(1)=0$.
5. So $G_n=-\tfrac23 f(n)$. ∎

**Theorem.** Let $p>3$ be prime. The least $T>0$ with $a_{n+T}=a_n$ for all $n\ge1$ is $T=p\cdot\operatorname{ord}_p(2)$, where $a_n=E'_n(1,1/4)\bmod p$.

*Proof.* Write $Q(n)=n^3-n$. Then $a_n=c\,Q(n)\,2^{-n}$ with $c=-2/3\ne0$ in $\mathbb F_p$.
- **$p\cdot\operatorname{ord}_p(2)$ is a period.** $Q(n)\bmod p$ depends only on $n\bmod p$, and $2^{-n}$ depends only on $n\bmod \operatorname{ord}_p(2)$. Both residues are unchanged when $n$ increases by $p\cdot\operatorname{ord}_p(2)$.
- **Every period is a multiple of it.** Suppose $T$ is a period. Then $Q(n+T)=2^{T}Q(n)$ for all $n\ge1$. This covers every residue class mod $p$. Both sides are polynomials in $n$ of degree $3<p$, so they agree as polynomials over $\mathbb F_p$.
  - Comparing the $n^3$ coefficients gives $2^T=1$, so $\operatorname{ord}_p(2)\mid T$.
  - Comparing the $n^2$ coefficients gives $3T=0$, so $p\mid T$.
  - Since $\gcd(p,\operatorname{ord}_p(2))=1$, it follows that $p\cdot\operatorname{ord}_p(2)\mid T$. ∎

**Consequences.**
- Conj. 4.15 holds exactly when 2 is a primitive root mod $p$. It therefore fails for every non-Mersenne $p\equiv\pm1\pmod 8$ (for example 17, 23, 41), and for others such as 43 and 73.
- For a Mersenne prime $p=2^k-1$ we have $\operatorname{ord}_p(2)=k$. Conj. 4.16 would need $k=2^{k-1}-1$, which holds only for $k=3$ ($p=7$). So 4.16 fails for every Mersenne prime $p>7$.

**Remark (weak reading).** Read "period" as "a period".
- Conj. 4.15 is then true, because $\operatorname{ord}_p(2)\mid p-1$.
- Conj. 4.16 is also true: a Mersenne prime $p>3$ satisfies $p\equiv7\pmod8$, so 2 is a quadratic residue and $\operatorname{ord}_p(2)\mid (p-1)/2$.

Under this reading, the special role of Mersenne primes disappears, so the authors cannot have meant it.

## Verification
- `check.py` computes $a_n$ from the explicit sum in the paper's Remark 4.1, for primes $5\le p\le 43$. For each prime it checks the closed form and computes the least period. The results match $p\cdot\operatorname{ord}_p(2)$; the run for larger primes did not finish within the time limit. The paper's cases $p=5$ (period 20) and $p=7$ (period 21) are reproduced.
- **Lean** (`solution.lean`, checker PASS, id `own_arXiv_2307_06325_Conjecture_4_15_and_Co_099cb784`, mode disproof):
  - The file defines $E_n(1,x)$ by the recurrence as a polynomial in `(ZMod p)[X]` and the sequence as `derivative` evaluated at `4⁻¹`.
  - "Period" is formalized as least period, over $n\ge1$.
  - `Statement` is the conjunction Conj415 ∧ Conj416. The theorem `solution : ¬ Statement` is proved, and so are separately `¬Conj415` (via $p=17$, period 136) and `¬Conj416` (via $p=31$, period 155).
  - In each case the file proves that the 4-component state $(E_n,E_{n+1},E'_n,E'_{n+1})$ at $x=4^{-1}$ returns to its initial value, using `decide +kernel`. Periodicity then follows by induction.
  - The general theorem above is not formalized.

## Uncertainty
- The disproof depends on reading "period" as least period, as argued above.
- I could not consult the published Involve version, Semantic Scholar or Zenodo. Prior-art searches (GitHub, partly rate-limited; web) found nothing on these conjectures.
- Conjecture 4.18 is not treated here.

## Correction (December 25, 2026): partly known before

Z. Ding, M. E. Zieve, 'Resolution of Five Conjectures About Reversed Dickson Polynomials', Algebra Colloq. 33 (2026), 671-676, online 1 December 2026, https://doi.org/10.1142/S1005386726000507 , settles five conjectures of the same source paper. We could only read the abstract, which does not say which five.

Only the remaining part is without an earlier source that we could find.
