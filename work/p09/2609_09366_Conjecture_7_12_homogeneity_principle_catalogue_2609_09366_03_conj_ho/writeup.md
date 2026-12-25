# Conjecture 7.12 (homogeneity principle) of arXiv:2609.09366 is false

**Source.** B. Cloitre, *Regular Arithmetic Functions, Volume I. Theory, Applications, Examples*, arXiv:2609.09366 (v2), §7.4, Conjecture 7.12. The definitions used are Definitions 6.1 and 6.2.

**Verdict.** Disproved by an explicit counterexample. Lean 4 / Mathlib checker: PASS, id `own_arXiv_2609_09366_Conjecture_7_12_b30b4c8e`, file `solution.lean`. Axioms used: propext, Classical.choice, Quot.sound.

## Definitions (from the paper)

A kernel is G : N* x N* -> R with G(n,n) != 0. For a forcing r, the coefficients a_k are fixed by

  sum_{k=1}^n a_k G(n,k) = r(n)   for n >= 1,

and A(n) = sum_{k<=n} a_k. With r(n) = n^{-beta}:

* **Transparent.** beta is transparent if A(n) = Xi n^{-beta} + o(n^{-beta}) for some constant Xi.
* **Threshold.** tau(G) = sup{a in R : every beta < a is transparent}.
* **RAF.** G is a RAF if tau(G) is finite and A(n) = O(n^{-tau(G)+eps}) for every beta >= tau(G) and every eps > 0. Its index is then alpha(G) = tau(G).
* **Transform (Def. 6.1).** G*(z) = lim_n (-z/n) sum_k G(n,k)(k/n)^{-z-1}, for Re z < 0.

**Conjecture 7.12.** Let G be a RAF with constant transform G* = c != 0. Let a_1 = 1 and sum_{k<=n} a_k G(n,k) = 0 for n >= 2. If A_0(n) ~ C_0 n^{-gamma} with gamma > 0 and C_0 != 0, then alpha(G) = gamma.

## Counterexample

Let G(n,k) = 1 for 1 <= k <= n, except for these entries:

* G(2,1) = 0;
* G(n,1) = 1 - n^{-3} for n >= 3;
* G(n,2) = 1 - n^{-2} for n >= 3.

Every diagonal entry equals 1.

**Exact solution for any forcing r.**

* Row n = 1 gives a_1 = r(1).
* Row n = 2 reads 0*a_1 + a_2 = r(2), so a_2 = r(2).
* Row n >= 3 reads A(n) - a_1 n^{-3} - a_2 n^{-2} = r(n).

Hence, for every n >= 3,

  **A(n) = r(n) + r(1) n^{-3} + r(2) n^{-2}.**

**Homogeneous solution.** Take r = delta_1. Then a_1 = 1 and A_0(n) = n^{-3} exactly for n >= 3. So gamma = 3 and C_0 = 1.

**Power forcing.** Take r(n) = n^{-beta}. Then A(n) = n^{-beta} + n^{-3} + 2^{-beta} n^{-2} for n >= 3. It follows that:

* **beta < 2.** A(n) = n^{-beta} + o(n^{-beta}), so beta is transparent with Xi = 1.
* **beta > 2.** Suppose A(n) = Xi n^{-beta} + o(n^{-beta}). Then A(n) = o(n^{-2}). This is impossible, because A(n) >= 2^{-beta} n^{-2} > 0. So beta is not transparent.
* **Threshold.** The two cases give tau(G) = 2.
* **beta >= 2.** Every term is O(n^{-2}), so A(n) = O(n^{-2+eps}). Hence G is a RAF with alpha(G) = 2.

**Transform.** Fix Re z < 0 and put s = -z, so Re s > 0. For n >= 3,

  (-z/n) sum_k G(n,k)(k/n)^{-z-1} = s n^{-s} sum_{k<=n} k^{s-1} - (-z/n)[n^{-3}(1/n)^{-z-1} + n^{-2}(2/n)^{-z-1}].

* **Correction terms.** They have modulus <= |z| c^{Re(-z-1)} / n, so they tend to 0.
* **Main term.** It tends to 1. By telescoping, n^s = sum_{k<=n}(k^s - (k-1)^s). Let E_k = s k^{s-1} - (k^s - (k-1)^s).
  * E_1 = s - 1.
  * For k >= 2, the mean value inequality applied twice gives |E_k| <= |s||s-1| sup_{[k-1,k]} y^{Re s-2}.
  * For 2 <= k <= n, that supremum is at most n^theta 2^{3/2} k^{-3/2}, where theta = max(0, Re s - 1/2) < Re s.
  * Hence |s sum k^{s-1} - n^s| <= |s-1| + C n^theta, and dividing by |n^s| = n^{Re s} gives a quantity that tends to 0.

So G* = 1, which is constant and nonzero.

Every hypothesis of Conjecture 7.12 therefore holds with gamma = 3, but alpha(G) = 2 != 3.

**Why the conjecture fails here.** The homogeneous trajectory only records the response to the forcing delta_1. The forcing n^{-beta} also excites column 2, through a_2 = 2^{-beta}, and the n^{-2} defect in column 2 is invisible to the homogeneous solution because there a_2 = 0. The same construction gives alpha = 2 with any gamma > 2 (replace n^{-3} by n^{-gamma}).

## Verification

* **Exact arithmetic.** `check.py` uses exact rationals for n <= 60. It confirms A_0(n) = n^{-3} for n >= 3, and the formula for A(n) at integer beta in {-2, 0, 1, 2, 3, 5}.
* **Transform.** `check.py` also evaluates the transform numerically. The values approach 1, slowly near Re z = 0, as the error term predicts.
* **Lean.** `solution.lean` contains the definitions (`Transparent`, `transparencyThreshold` in EReal, `IsRAF`, `HasConstantTransform`), `Statement`, and `theorem solution : ¬ Statement`. The checker accepted it.

## Remarks

* **Alternative counterexample.** The scout's counterexample is also correct in outline: it modifies column 1 of the Appendix K kernel. The kernel above is simpler and self-contained.
* **Typo in Prop. K.2.** It states A_0(2) = 1/2 and C_0 = 4.856. The direct computation gives A_0(2) = 1/6 and C_0 = 1.6187, which agrees with Prop. 7.13. This does not affect our argument.
* **Prior art.** `prior.py` found no tracker entry, and its GitHub hits were unrelated. Web searches found no disproof. Zenodo, Semantic Scholar, the Palomar registry and GitHub keyword search could not be reached (blocked or rate-limited). Only v2 of the paper was read.

## Uncertainty

The Lean statement follows Definitions 6.1 and 6.2 literally. Two modelling choices:

* The transform is required to exist and equal c for every z with Re z < 0. Its continuation is then the constant c.
* Transparency quantifies over all solutions of the defining system. The solution is unique, and our proof also constructs it explicitly.

If the author intended additional implicit hypotheses, the kernel might not apply. Examples would be kernels close to a profile g(k/n), or a condition on every column, as in the Green estimate of Theorem 6.6. As printed, the conjecture is false.

## Scope (added after review)

- The conjecture is refuted as printed in v2 of the paper; "for all z" is read as the limit for Re z < 0 with constant
  continuation, as in Section 6.3 of the paper.
- The paper already warns (Section 7.4) that the homogeneous trajectory controls only the first inverse column, and its
  Theorem 6.5 gives a counterexample when the RAF hypothesis is dropped. New here: the statement fails with that hypothesis too.
- Nothing is said about versions with an added hypothesis on every column, nor about whether gamma < alpha can occur.

## Prior art, repeated 25 December 2026 with the repaired lookup

GitHub issues and pull requests that name arXiv:2609.09366: seven, all about OEIS sequences, none about this conjecture.
Two further web searches and a text search in local copies of several public collections of AI-assisted solutions found no
earlier proof or disproof. NOT searched: Zenodo, the Palomar registry, Semantic Scholar (blocked on this machine).
