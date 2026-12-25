# arXiv:2511.03847, Remark 3(2): already solved

**Source.** D. Altizio, *Zeros of Stern polynomials in the complex plane*, arXiv:2511.03847v1, Section 4.3, Remark 3(2).

**Statement.** For every integer n >= 1 and every complex z with |z-2| <= 1, |1+z+...+z^{n-1}| >= min(n, 2 pi).

**Verdict: already solved (true).** The proof is not ours.

- Proof: repository `the-omega-institute/trureturing`, `D5/S3/Zeros/AltizioStrongDiskBound.lean`, theorem `result : claim`,
  revision `6f15197a76bdfa4c5c7527834a3473a82aabbc8c` (dated 14 Dec 2026), their issue #44313. `claim` is
  `∀ n : ℕ, 0 < n → ∀ z : ℂ, ‖z - 2‖ ≤ 1 → min (n : ℝ) (2 * Real.pi) ≤ ‖∑ k ∈ Finset.range n, z ^ k‖`, the statement above word for word.
- Also recorded as proved (problem 8E5C) in the Lean4Human repository
  `L4H-20261218-070320-C6D1-AltizioNormalizedGeometricSumMinimumLimit`, which concerns the limit in Remark 4.

**Their argument, as we read it.** G_n has no zero in the disk, so |G_n| is minimal on the circle |z-2|=1. There put u=|z-1|^2,
so |z|^2=1+2u, 2 Re z=2+u, and |G_n|^2=Q_n(u) for an integer polynomial Q_n with Q_n(0)=n^2.

- n <= 11: all coefficients of Q_n are nonnegative, so |G_n| >= n.
- 12 <= n <= 15: only the linear coefficient is negative; completing the square gives Q_n > 100 > (2 pi)^2.
- n >= 16, Im z >= 0, z != 1: with s=|z-1|, r=|z|, phi=n arg z, x=ns,
  s^2|G_n|^2=(r^n-1)^2+4 r^n sin^2(phi/2) and r^n-1 >= n s^2+n(n-2)s^4/2.
  For x >= 2 pi the radial term suffices. For x <= 4 pi/3 concavity of sine suffices.
  In between, |G_n|^2 >= x^2+(n-2)x^4/n^2+n^2(2 pi-x)^2/pi^4, and completing the square needs only 256(n-2)/81 > 4 pi^2.

**What we checked.** We read the statement and the Lean source of this file (no `sorry`, no added axiom in it). `check.py` recomputes the
polynomials Q_n and the completed-square constants in integers, and tests the identity and the bound numerically.
**What we did not check.** We did not compile their Lean files. The repository's own record lists only the
axioms propext, Classical.choice and Quot.sound. MathOverflow, Zenodo and Semantic Scholar could not be opened from this machine.
