# Conjecture 3.30 of "Stack-sorting with Stacks Avoiding Vincular Patterns"

**Source.** W. Zhao, arXiv:2410.17057v1, Conjecture 3.30 (page 11).

**Verdict.** The conjecture is true. Complete proof below; it is also formalized in `solution.lean`
(accepted by the Lean checker, axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Statement

Let σ = 231 with the letters 2 and 3 underlined (required to be adjacent). SC_σ reads a permutation
from left to right with one stack: before the next letter x is pushed, the top of the stack is popped to the output as
long as the stack with x on top, read from top to bottom, would contain σ; at the end the
stack is popped to the output. s = SC_21 is West's map, and Sort_n(SC_σ) is the set of t in S_n with
s(SC_σ(t)) = 12...n. By Knuth's lemma (Lemma 3.1 of the paper) this means that SC_σ(t) avoids 231.

**Theorem.** For n ≥ 1, |Sort_n(SC_σ)| = S_{n-1}, the large Schröder number (1, 2, 6, 22, 90, ...).

The paper checks the numbers up to n = 9 and characterizes the class by avoidance of 1324 and a mesh
pattern on 2413. The proof below does not use that characterization.

## Step 1. The state of the machine

Call t *good* if SC_σ(t) avoids 231. We build permutations by inserting a new last letter: for a
permutation t of {0,...,N-1} and 0 ≤ x ≤ N, let t·x be t with all letters ≥ x raised by one, followed by x.
Every permutation of {0,...,N} is t·x for exactly one (t,x). Let (out, stack) be the state after reading
t. Reading one more letter x turns out+stack (stack from top to bottom) into the same word with x inserted at
the place where the remaining stack begins. Hence if t·x is good, so is t.

Let t be good, N ≥ 1, and write stack = D 0 R (top to bottom). As 0 follows out and D, and SC_σ(t) = out D 0 R
avoids 231, out D is decreasing. The stack avoids σ. So:

* **x = 0:** nothing is popped, as 0 cannot play the "2". The new state is out, 0 D 0 R (old letters
  raised), i.e. new D empty and new R = D 0 R. t·0 is good: 0 cannot be the "2" or "3" of a 231, and it
  is not the "1" as out is decreasing.
* **x > 0:** the pops remove exactly the letters of D that are ≥ x (old values): while the top d is ≥ x, x, d+1, 0 is
  a forbidden pattern; afterwards the top is < x and nothing is forbidden. New out = out, D_{≥x} (raised);
  new D = x, D_{<x}; new R = R (raised).

When is t·x good for x > 0? A 231 that uses the new x has x as
"1" (impossible, since out D is decreasing), as "3" (exists iff some letter before x is smaller than x, because of
the later 0; this means some o in out has o < x), or as "2" (a later c > x, then a < x; both must lie in R,
because D_{<x} and 0 are < x). So x is insertable iff

(C) x ≤ o for all o in out, and there are no c, a in R, c before a, with a < x ≤ c.

Let A be the set of x in {1,...,N} with (C).

## Step 2. The generating tree

Write D = d_r > ... > d_1. The *label* of t is the list (g_r, ..., g_0), where g_r = #{x in A : x > d_r},
g_i = #{x in A : d_i < x ≤ d_{i+1}} for 0 < i < r, and g_0 = #{x in A : x ≤ d_1} (g_0 = #A if D is empty).

* **x = 0.** Every pair (d,0), d in D, is now in R, so the new insertable set is
  {1} ∪ {z+1 : z in A, z > max D}. The new label is (1 + g_r).
* **x in A.** Suppose x lies in the group counted by g_i and is the j-th smallest element of it. From (C) for the new state:
  y ≤ x is insertable iff y is in A; y > x is insertable iff y-1 is in A and y-1 ≤ d for every popped d
  (for y > x and a pair (c,a) of R: if c ≥ x then a ≥ x since x satisfies (C), so the condition is just shifted).
  Popped are exactly d_r,...,d_{i+1}. The new label is (g_i+1-j, j, g_{i-1}, ..., g_0).

So the labels of the good children of t are

(g_r,...,g_0) → (1+g_r), and (g_i+1-j, j, g_{i-1},...,g_0) for 0 ≤ i ≤ r, 1 ≤ j ≤ g_i.

The permutation of size 1 has label (1). If f(k,l) is the number of nodes k generations below label l, then
|Sort_n| = f(n-1,(1)).

## Step 3. Solving the recursion

All series are in z over the integers. S = Σ S_n z^n satisfies S = 1 + zS + zS²; let F = zS, so F = z + zF + F².

Let E in Z[[y]][[z]] be the solution of E = 1/(1-y) + zE² (E = c·Cat(cz), c = 1/(1-y)). Put
G = E(1 + z/(1 - z - F - zE)). The denominator has constant term 1 in z.

**Claim.** (y - z - zyE) G = y/(1-y) - F.  (*)

Proof. Let θ = zE and Δ = 1 - z - F - θ. Then GΔ = E(1-F-θ), and by the equation of E,
(y - z - yθ)E = y/(1-y) - θ. So Δ·(LHS) = (c - 1 - θ)(1-F-θ), and Δ·(RHS) = (c - 1 - F)(1-z-F-θ). Their
difference is z(c-1) - θ(1-θ) + F - zF - F² = (zc - θ + θ²) + (F - z - zF - F²) = 0. Δ is invertible. ∎

Let e(g), U(g) be the coefficients of y^{g-1} in E, G for g ≥ 1, and e(0) = 1, U(0) = 1 + zU(1). The coefficient
of y^0 in (*) gives zU(1) = F, i.e. **U(1) = S**. With A(g) = U(g) - 1 - zU(g+1), the coefficients of y^g in (*) give
A(g) = z·[y^{g-1}](EG) for g ≥ 1. Also A(0) = 0. Since EG = G/(1-y) + E·(zEG),

(1) A(g) = z Σ_{b=1..g} U(b) + z Σ_{b+j=g+1} e(b)A(j),  (2) e(g) - 1 = z Σ_{b+j=g+1} e(b)e(j)  (b, j ≥ 1).

For lists define W() = 0, W(g, rest) = A(g) + e(g)W(rest), and V(l) = 1 + zU(1+head l) + W(l). Then
V(g, rest) = U(g) + e(g)W(rest) and V(g) = U(g). For the list (g, rest),

z Σ_{j=1..g} V(g+1-j, j, rest) = z Σ_b U(b) + z Σ e(b)A(j) + (z Σ e(b)e(j)) W(rest) = A(g) + (e(g)-1)W(rest) = W(g,rest) - W(rest),

so by induction on the length, W(l) = z·(sum of V over the children of l of the second kind). Hence
V(l) = 1 + z·(sum of V over all children of l). This recursion determines the coefficients, so
V(l) = Σ_k f(k,l) z^k. Therefore Σ_k f(k,(1)) z^k = V(1) = U(1) = S, and |Sort_n| = S_{n-1}. ∎

## Checks

* `check.py`: from the definitions, |Sort_n| = S_{n-1} for n ≤ 8 (and s∘SC_σ = id agrees with avoiding 231); the generating
  tree rule agrees with the actual insertable values and labels for all good permutations up to n = 7;
  the label recursion gives the Schröder numbers up to n = 13.
* `solution.lean`: the full statement (with s and SC_σ defined as stack machines, and Mathlib's
  `Nat.largeSchroder`) and proof, following the steps above, including Knuth's lemma.

## What remains uncertain

Only novelty. Web searches (extracts only) showed no proof of this statement. GitHub search was rate-limited, and Zenodo,
the Palomar registry and Semantic Scholar were not reachable, so these were not searched. One search summary
mentioned a journal version (Discrete Mathematics, 2025); I could not confirm that it exists or see one, so whether
a later version of the paper settles the conjecture is not checked.

## References

* W. Zhao, Stack-sorting with Stacks Avoiding Vincular Patterns, arXiv:2410.17057.
* C. Defant, K. Zheng, Stack-sorting with consecutive-pattern-avoiding stacks, arXiv:2008.12297 (background, cited by the source).
* OEIS A006318 (large Schröder numbers; as cited in the source).
