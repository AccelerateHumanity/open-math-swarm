# Arxiv.«1601.03081».crystals_components_unique: status notes

## Formal statement
`IsCrystalWithComponents n a b := Odd n ∧ 1 < a ∧ 1 < b ∧ n = a*b ∧ 2(a+1)(b+1) ∣ (a+b)^2 + (ab+1)^2`.
Target: for any n, a, b, c, d with IsCrystalWithComponents n a b and IsCrystalWithComponents n c d, we have {a,b} = {c,d} as Finsets.
This is a faithful formalization of the uniqueness conjecture in Abrate–Barbero–Cerruti–Murru. Ordered pairs are compared as sets, so swapping a and b is allowed. Since a, b > 1, no degenerate cases slip through. I found no formalization flaw.

## Prior art
- PR #10585 (synsis, open) on google-deepmind/formal-conjectures adds the Vieta-chain characterization and several uniqueness *variants*: same ratio k, ratio k = 3, n with at most 2 distinct prime factors, and n with at most one prime factor ≡ ±1 mod 8. It does **not** prove the main statement. I read it from the git diff of refs/pull/10585/head.
- Web searches found no resolution. I could not use the arXiv, Zenodo or Palomar pages directly.

## Rigorous reduction (checked by hand)
Since n is odd, a and b are odd. Put u = (a+1)/2 and v = (b+1)/2, both ≥ 2. The API lemmas in the file show that the condition is equivalent to (a+1)(b+1) ∣ (a+b)^2, that is, uv ∣ (u+v-1)^2. Write k = (u+v-1)^2/(uv).

- **k ≤ 2 is impossible.** It forces (u-1)^2 + (v-1)^2 ≤ 1, so u = v = 2, and then 9 = 4k, which has no integer solution.
- **u = v is impossible.** It gives (2u-1)^2 = k u^2, but u ∤ (2u-1)^2 for u ≥ 2.
- **Descent.** Take 1 ≤ u < v. The other root of the quadratic in v is v' = (k-2)u + 2 - v = (u-1)^2/v. It is an integer, and 0 ≤ v' < u. Also v' = 0 exactly when u = 1, and then v = k. So every solution comes from ascending from (1, k) through u_0 = 1, u_1 = k, u_{j+1} = (k-2)u_j + 2 - u_{j-1}.
- Hence the crystals are exactly n(k,m) = (2u_m - 1)(2u_{m+1} - 1) with m ≥ 1, for:
  - k = 3: the chain is 1, 3, 4, 3, 1, ..., so the only crystal is 35;
  - k ≥ 4: the chain is strictly increasing.

Explicit forms:
- u_2 = (k-1)^2 and u_3 = k(k-2)^2.
- For k = 4, u_j = j^2. This gives the polynomial family F2: n = (2j^2-1)(2(j+1)^2-1).
- For m = 1 we get the polynomial family F1: n = (2k-1)(2k^2-4k+1).
- For k ≥ 5, the chains grow exponentially.

Within a fixed k, n is increasing in m. For fixed m, n(k,m) is increasing in k. So any collision needs (k,m) ≠ (k',m') with m ≠ m' and k ≠ k'. In other words, the conjecture says that integral points are missing on the infinite family of curves n(k,m) = n(k',m').
- Example: F1 against the m=2 chains gives the curve 2k(k-1)(2k-3) = 2v(v-1)(v-2)(2v^2-6v+3), of genus 4.
- F1 against F2 gives a curve of genus 3.

## Computation
1. `brute.py` brute-forces from the definition for n < 3·10^6. It finds 134 crystals, all with unique components, and the set matches the chain classification exactly.
2. `chk2.c` uses exact 128-bit arithmetic with no overflow, since values stay ≤ 10^36 < 2^127. It enumerates:
   - F3: all k ≥ 5, m ≥ 2, giving 12,136,596 values ≤ 10^36. These are sorted, and the check finds no duplicates.
   - It then tests each F3 value for membership in F1 and in F2, by exact inversion (a float estimate followed by an exact adjustment loop).
   - It tests every F2 value (j from 3 up to 707,106,780) for membership in F1.

   Result: **no n ≤ 10^36 has two distinct crystal decompositions.** A self-test confirms that the inversion is exact.

This extends the unchecked earlier report, which stopped at 2·10^27.

Scripts are in /home/user/open-math-swarm/work/q03/scratch/Arxiv_1601_03081_UniqueCrystalComponents/.

## What remains
A uniform Diophantine argument across all chain-index pairs. Each single pair of families is a curve of genus ≥ 3 with one place at infinity, so Runge's method does not apply, and Siegel/Baker-type methods would be needed for each pair. I have no proof, and the problem looks hard.
