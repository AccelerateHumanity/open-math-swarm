# Referee report: 2609.17806 Conjecture 4.11(2), claimed disproof of the literal statement

**Verdict: the claim holds (refuted = false).** The literal statement is false because of the CM newforms of level q^2. The squarefree version (Martin) is not touched.

## Statement check
I read the paper text (arXiv 2609.17806v1, around line 3680). Conjecture 4.11(2) says: "There exists a d0 such that Q(a_p(f)) = K_f for all newforms f in S_2^{new,sigma}(N) with [K_f:Q] >= d0 and all primes p not dividing N."
- Part (2) has no "100% of N" qualifier.
- The paper never assumes N is squarefree. Sign patterns are defined for general N (line 176).
- Proposition 4.13 assumes "the conclusion holds for N", so it uses (2) level by level.
- The write-up quotes the statement correctly.

## Step-by-step check
1. **Hecke character.** eps(-1) = (-1/q) = -1 for q = 3 mod 4, so psi is well defined on principal ideals. Any extension to all ideals prime to q is a Hecke character of infinity type (1,0). Its conductor cannot be (1), because psi((-1)) would then be -1. On integers, psi((n)) = (n/q) n = chi_K(n) n. OK.
2. **Newform.** Level |d_K| N(cond) = q^2 and nebentypus chi_K * (psi|_Z / id) = chi_K^2 = 1. This is the standard Hecke/Shimura theorem, and these are Gross's forms A(q). OK.
3. **Inert primes.** For inert l, a_l = 0, so Q(a_l) = Q. OK.
4. **Size of n.** If p^k = (delta), then delta is not rational (p is not equal to pbar), and x is nonzero (otherwise q would divide 2^k). So 2^{k+2} >= q+1. OK.
5. **Degree.** gamma^n = +-beta, so (gamma) = p O_M by unique factorization. N_{M/K} gives p^e = (N gamma), so n divides e. OK.
6. **Field degree.** |gamma|^2 = 2 and psi((2)) = (2/q) 2 = 2 for q = 7 mod 8. So gamma is a root of x^2 - a_2 x + 2, and n <= [Q(gamma):Q] <= 2[K_f:Q]. OK.

Each step is correct. The argument is complete. Independently, Gross's theorem (dim A(q) = h(-q)) together with Siegel's theorem h(-q) -> infinity gives the same conclusion.

## Independent computation (referee/check.py, mpmath at 400 digits)
- For 20 primes q = 7 mod 8 up to 479, I formed prod_j (X - 2 Re(gamma_j)), with gamma_j running over the n-th roots of eps(beta) beta.
- In every case the coefficients are integers (error < 1e-50) and the polynomial is irreducible of degree n = ord[p].
- In every case 2^{n+2} >= q+1.
- Example: q = 311 gives n = 19, matching the write-up.

## Prior work
- cloud/prior.py: no hits. Zenodo, Palomar and Semantic Scholar are blocked on this machine and were NOT searched.
- Web search (extracts only): the mechanism is folklore. CM forms have a_p = 0 at inert primes, CM forms need square level, and Martin and Tsaknias restrict to squarefree level, where there are no CM forms.
- I found no explicit statement that 2609.17806's Conjecture 4.11(2) is false. The disproof amounts to pointing out a dropped hypothesis, so it is closer to a misstatement (ill_posed) than to a deep result.

## Remarks
- The verdict depends on the literal reading: any N, and (2) not inheriting "100% of N". The write-up states this caveat honestly.
- Under the reading "for 100% of N", the counterexample does not apply.
- verify.py has a leftover placeholder line (`h = ...`). It is harmless.
