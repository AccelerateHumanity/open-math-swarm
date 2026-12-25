# Zhao's Conjectures 4.14, 4.19 and 5.2 on SC_{1 23}

**Source.** W. Zhao, *Stack-sorting with stacks avoiding vincular patterns*, arXiv:2410.17057v1 (also Discrete Mathematics 2025, doi 10.1016/j.disc.2025.114834; journal version not opened).

**Verdict: already solved (all three conjectures are false).** The refutation was published before this work, in the public repository `the-omega-institute/trureturing`: issue #8634 (its title names 4.14, 4.19 and 5.2) and pull request #8682, merged 2026-09-18, file `D5/S1/Words/Patterns/ZhaoVincularPreimageRefutations.lean`. We read that file: it proves in Lean that 4.14 fails (129 preimages of 765432819, n = 9) and that 5.2 fails (32415 and 43215 have 5 and 8 preimages, n = 5). It contains no theorem on 4.19. We did not compile it, and we could not open the text of the issue. We found it only after doing the work below, which uses the same counterexamples and claims no priority for 4.14 and 5.2.

## Statements

`1 23` has 2 and 3 underlined (checked on the PDF pages): the stack, read from top to bottom, may not contain x ... y z with y, z adjacent and x < y < z. SC reads the input from left to right; before pushing x it pops while the stack with x on top contains the pattern; at the end the stack is emptied. The paper's Figure 4, 514362 -> 632415, is reproduced. F(pi) = |SC^{-1}(pi)|, M_n = max of F over S_n.

- 4.14: for n >= 2, M_n = 2^{n-2}, and the same for `3 21`.
- 4.19: the maximum is attained only at (n-1)(n-2)...1 n (for `3 21`: 23...n 1).
- 5.2: for n >= 3 the second-largest number of preimages is 2^{n-3}, attained by exactly 2n-2 permutations.

`3 21` follows from `1 23` by complementing (Lemma 2.1 of the paper).

## Lean (accepted by our checker; axioms propext, Classical.choice, Quot.sound)

- `solution.lean`: not 4.14, by 144 preimages of 765432819.
- `solution_4_19.lean`: not 4.19, at n = 8: 65432718 has at least 64 preimages and 76543218 at most 64.
- `solution_5_2.lean`: not 5.2, at n = 5.

## What goes beyond the earlier refutation

We found none of the following in the sources we could search. It is proved on paper and tested numerically, not formalised.

### 1. A decomposition

**(a)** If m is smaller than every letter of v, then SC(m v) = SC(v) m. The letter m at the bottom could only play z, impossible as y < z = m, or be popped, impossible since a stack of two letters has no pattern. The first letter of any input is the last letter of the output. Hence F(w m) = F(w) if m is the minimum.

**(b)** Let n be the maximum and v = m_1 v_1 m_2 v_2 ... m_k v_k, with the m_i the left-to-right minima of v. Then SC(n v) = SC(v_1) m_1 SC(v_2) m_2 ... SC(v_k) m_k n.
*Proof.* While m_i lies just above n and letters of v_i are read, n could matter only as z with y = m_i, needing x < m_i; so n plays no role and (a) applies. When m_{i+1} < m_i arrives, m_{i+1}, m_i, n is a pattern as long as m_i is in the stack, so everything above n is popped. []

Therefore, for a word sigma on the letters below n,

F(sigma n) = sum over factorisations sigma = B_1 ... B_k, each B_i ending in a left-to-right minimum of sigma, of the product of F(B_i without its last letter),   (1)

with F(empty) = 1; the sum is 0 if sigma is non-empty and does not end in its minimum. For sigma = (n-1)...1 all interiors are decreasing and have F = 1, which gives 2^{n-2} (Lemma 4.15).

### 2. An explicit family

Let sigma_{p,q} be the word with p decreasing low letters followed by q pairs "high low", the highs increasing above all lows and the lows continuing to decrease. Let A(p,q) = F(sigma_{p,q} n), n = p+2q+1. Then A(0,0) = 1, A(p,0) = 2^{p-1} for p >= 1, and A(0,q) = A(2,q-1) for q >= 1, since these are the same permutation. For p, q >= 1 the last block of (1) either consists of the last j pairs, or contains i >= 1 of the first p lows, so

A(p,q) = sum_{j=1..q} A(p,q-j) A(0,j-1) + sum_{i=1..p} A(p-i,0) A(i,q-1).   (2)

For q = 1: **the permutation (n-2)(n-3)...2 (n-1) 1 n has exactly n 2^{n-5} preimages (n >= 4).** Indeed, with p = n-3, (2) reads 2^{p-1} + (p-1) 2^{p-2} + 2^{p-1} = (p+3) 2^{p-2}.

Consequences.
- 4.14 fails for **every** n >= 9, as n/8 > 1, and M_n / 2^{n-2} is unbounded. By exhaustive computation it holds for 2 <= n <= 8.
- 4.19 fails for every n >= 8 (a tie at n = 8).
- 5.2 fails for every n >= 5: 2^{n-2} and n 2^{n-5} both exceed 2^{n-3} and differ unless n = 8. For n = 8 the exhaustive search gives 64, 56, 48, ...

### 3. Exponential growth of the maximum

**M_n = max F(pi) over pi ending in n.** Induct on n, starting from an optimal pi with last letter e < n. If the letter before e is not e+1, Lemma 4.16 lets us raise e without decreasing F. If it is e+1, the bijection in the proof of Lemma 4.17 (which does not use the conjecture) gives F(pi) <= M_{n-1}. By induction M_{n-1} = F(sigma' (n-1)) for some sigma', and by (1), F((n-1) sigma' n) >= F(sigma' n) = M_{n-1}, where the first block is the single letter n-1. So the unconditional part of Corollary 4.18 survives.

Put b_m = M_{m+1}. Placing sigma above tau and cutting between them in (1) gives b_{s+t} >= b_s b_t. Berlow's bound gives b_m <= C_m < 4^m. So L = lim M_n^{1/n} exists and L <= 4.

**Theorem. L >= (3+sqrt 3)/2 = 2.36602...**

*Proof.* Let D = x/(1-2x), T = sum_{p>=1,q>=0} A(p,q) x^p y^q and E = sum_q A(0,q) y^q. By (2), T - D = yET + y(1+D)T, so T = D/(a - yD) with a = 1 - y - yE. Hence [x^1]T = 1/a and [x^2]T = 2/a + y/a^2. As E = 1 + y [x^2]T, the series r = y/a satisfies E = (1+r)^2 and

y = phi(r) = r/(1+2r+2r^2+r^3).

phi increases up to r_c = 0.565..., the positive root of 1 = 2r^2+2r^3. As r(y) has non-negative coefficients, it converges and inverts phi for 0 <= y < phi(r_c). Now put x = z, y = z^2: the coefficient of z^m in T(z,z^2) is S_m = sum_{p+2q=m, p>=1} A(p,q) <= (m/2+1) b_m. Its denominator is a - yD = y(1/r - z/(1-2z)). Let r_0 = (sqrt 3 - 1)/2 = 0.366... < r_c, so 2r_0^2+2r_0 = 1, and z_0 = 1/(2+r_0). Then z_0/(1-2z_0) = 1/r_0. Also phi(r_0) = z_0^2, because 1+2r+2r^2+r^3 = r(2+r)^2 is equivalent to 2r^2+2r = 1. So the denominator tends to 0 as z increases to z_0, while D stays positive. The series T(z,z^2), having non-negative coefficients, therefore has radius of convergence at most z_0, and limsup S_m^{1/m} >= 2+r_0 = (3+sqrt 3)/2. Since S_m <= (m/2+1) b_m, the theorem follows. []

Not claimed: that this bound is sharp. For 9 <= n <= 13 the maximum over all permutations is attained in this family (among permutations ending in n, uniquely, at q = 1). Among words of highs and lows as above it is attained there for n <= 17.

## Computation

- `sc_max.cpp`: all of S_n for n <= 10; all inputs starting with n for n <= 13 (enough by section 3). Maxima for n = 2..13: 1, 2, 4, 8, 16, 32, 64, 144, 320, 704, 1536, 3328.
- `family.py`: recursion (1) against brute force for all high/low words up to length 8; optimal words up to n = 17.
- `growth.py`: recursion (2) against (1) for p <= 12, q <= 7; the formula n 2^{n-5} for n < 200; the series identity; the growth rate (ratio of consecutive S_m at m = 300: 2.366025).
- `genlean.py`: writes the Lean files from preimage lists produced by `gen.py`.

## Not searched

Zenodo, the Palomar registry and Semantic Scholar are blocked here, and part of the GitHub queries hit rate limits.
