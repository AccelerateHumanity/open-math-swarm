# Referee report: Property S for alternating groups (arXiv:2406.06036, Conjecture 1.3)

**Verdict: not refuted.** Every step was re-derived; no gap found.

- **Statement.** Compared with the text of the paper: definitions of s, Gamma_e, Property S and Conjecture 1.3 agree.
- **(R) Reduction.** Correct, including the values on split classes: a non-self-conjugate pair contributes (Gamma-T)/2 and the self-conjugate characters T, total (Gamma+T)/2. The sum of e_mu Gamma_mu is s_n + c. Then 2s <= t + F + s' + c + sqrt(c) W, and Property S is 2s <= 2(t+F), which gives (*).
- **(A)** Midpoint inequality for a convex function; the exponent is right.
- **(B)** Recurrence for the normalised ratio and the elementary bounds re-derived; at n = 62, 0.1867 >= 0.1783; monotone afterwards.
- **(C)** z_mu = j m_j z_{mu^-}, injectivity, R_8 = 1.595 and the constants 1.52 and 0.477 all check.
- **(D)** Facts (i)-(iii), the square-root recursion (including that x on C and C' is determined by one image) and the induction check; the constant is 0.970 at n = 18 and decreases.
- **Conclusion.** 0.130 + 1.01*0.488 = 0.623 < 0.63. The corollary follows too.
- **Finite range.** `referee/check.py` (own code, integer arithmetic, square roots rounded up) proves (*) with F dropped for 5 <= n <= 59; worst ratio 0.60577 at n = 5. This removes the floating-point caveat. n = 3: 5.464 <= 6; n = 4: 10.293 <= 12. The base cases of (B), (C), (D) are confirmed (0.6090 and 0.6142; 2.7474 at n = 4; 0.75).
- **Direct check.** Own Murnaghan-Nakayama tables for 2 <= n <= 15: s(A_n) = 1, 3, 8, 19, 52, 140, 479, 1464, ... and Gamma_e = 1, 3, 6, 16, 46, 126, 448, 1366, .... Terms up to n = 9 (resp. n = 8) agree with search extracts of OEIS A086808 and A007002 (the entries themselves were not opened). Largest ratio 4/3 at n = 4.

**Minor remarks.** OEIS A086808 (according to a search extract, terms to n = 36) should be cited as earlier numerical data. The Lean file does not contain a proof of the theorem; it was not reviewed.

**Prior art.** No settlement found by cloud/prior.py or five web searches. Some GitHub queries were rate limited; Zenodo, Palomar and Semantic Scholar were blocked. Novelty is therefore not certain.
