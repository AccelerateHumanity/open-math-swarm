# Sugimoto's partition inequality (arXiv:2304.10708, Conjecture 5.2): proof

**Source.** M. Sugimoto, *Harada's conjecture II for the finite general linear groups and unitary groups*, arXiv:2304.10708v3, Conjecture 5.2. Hida and Sugimoto (arXiv:2501.03527, Remark 3.12) restate it, citing it as [10, Conjecture 4.2], and write "We have not been able to prove these stronger inequalities".

**Statement.** For a partition λ of n with l = l(λ) parts and conjugate λ', let
Ψ(λ) = C(l,2) + Σ_i (i−1)λ_i + Σ_j λ'_j λ'_{j+1}. Then for every n ≥ 7,

  p(n)·C(n,2) − Σ_{λ⊢n} Ψ(λ) > 0.

**Verdict.** True. The proof below is complete. It is formalized in `solution.lean`, accepted by the checker as `own_arXiv_2304_10708_Conjecture_5_2_fdaeb668` with axioms propext, Classical.choice and Quot.sound only.

## Proof

Notation: p(0)=1; σ(m)=Σ_{d|m} d; σ₂(m)=Σ_{d|m} d²; n(λ)=Σ_i (i−1)λ_i = Σ_j C(λ'_j,2); N(n)=Σ_{λ⊢n} n(λ); m_j(λ)=λ'_j−λ'_{j+1} is the multiplicity of the part j.

**Step 1 (counting).** For j,k ≥ 1, removing k copies of j shows #{λ⊢n : m_j(λ) ≥ k} = p(n−jk), read as 0 if jk>n. So for any f,

  Σ_λ Σ_j f(j) m_j(λ) = Σ_{j,k≥1} f(j) p(n−jk) = Σ_{m=1}^n (Σ_{d|m} f(d)) p(n−m).  (1)

With f(j)=j this is the classical identity n p(n) = Σ_{m=1}^n σ(m) p(n−m).  (2)

Also m_j(m_j+1)/2 = Σ_{k≤m_j} k. By the symmetry of jk this gives Σ_λ Σ_j m_j(m_j+1)/2 = Σ_{j,k} k p(n−jk) = n p(n).  (3)

**Step 2 (Σ_λ Ψ(λ) = 3N(n)).** From λ'_1=l we get Σ_j m_j² = 2Σ_j λ'_j² − l² − 2Σ_j λ'_jλ'_{j+1}. Also Σ_j λ'_j² = 2n(λ)+n and Σ_j m_j = l. Hence

  2Ψ(λ) = 6n(λ) + 2n − Σ_j m_j(m_j+1).

Sum over λ and use (3).

**Step 3 (N in terms of σ₂).** Conjugation permutes the partitions of n, so N(n) = Σ_λ Σ_j C(j,2) m_j(λ). By (1) and (2), 2N(n) = Σ_m σ₂(m)p(n−m) − n p(n).

**Step 4 (a second-order identity).** Write n = m+(n−m) in n·Σσ(m)p(n−m) and apply (2) to (n−m)p(n−m). This gives

  n² p(n) = Σ_{m=1}^n [ mσ(m) + (σ∗σ)(m) ] p(n−m), where (σ∗σ)(m)=Σ_{a+b=m, a,b≥1} σ(a)σ(b).

Combining Steps 2–4,

  **n(n−1)p(n) − 2Σ_λ Ψ(λ) = n(n+2)p(n) − 3Σ_m σ₂(m)p(n−m) = Σ_{m=1}^n c(m) p(n−m)**,  (4)

  c(m) = mσ(m) + (σ∗σ)(m) + 2σ(m) − 3σ₂(m).

It remains to show that the right side of (4) is positive for n ≥ 7.

**Step 5 (c(m) ≥ 0 for m ≥ 5).** For m = 1,…,9, c(m) = 0, −2, −4, −4, 2, 16, 38, 80, 128. For 5 ≤ m ≤ 31 nonnegativity is a finite computation. In general σ(m) ≥ m, so (σ∗σ)(m) ≥ Σ_{a+b=m} ab = (m³−m)/6, and σ₂(m) = m² Σ_{d|m} d^{−2} ≤ 2m². For m ≥ 31 therefore

  c(m) ≥ m² + (m³−m)/6 + 2m − 6m² = m²(m−30)/6 + 11m/6 > 0.

**Step 6 (p(n) ≤ p(n−1)+p(n−2) for n ≥ 2).** Partitions containing a 1 number p(n−1). For each partition with no part 1, choose any part s ≥ 2 and replace it by s−2 ones. The result is a partition of n−2 with exactly s−2 ones, so s, and then the original partition, can be recovered. The map is injective.

**Step 7 (conclusion).**

*n ≥ 9.* Put a = p(n−8) > 0, b = p(n−9). By Step 6, p(n−7) ≤ a+b, p(n−6) ≤ 2a+b, p(n−5) ≤ 3a+2b, p(n−4) ≤ 5a+3b, p(n−3) ≤ 8a+5b, p(n−2) ≤ 13a+8b. Hence

  2p(n−2)+4p(n−3)+4p(n−4) ≤ 78a+48b < 80a+128b = c(8)p(n−8)+c(9)p(n−9).

All other terms of (4) are ≥ 0 by Step 5, so (4) is positive.

*n = 7, 8.* With p(0..6) = 1,1,2,3,5,7,11, the sum (4) equals
−2·7−4·5−4·3+2·2+16·1+38·1 = 12 for n=7, and
−2·11−4·7−4·5+2·3+16·2+38·1+80·1 = 86 for n=8.
These match the paper's Table 4: 2(315−309) = 12 and 2(616−573) = 86. ∎

## Consequences

- By Step 2 the theorem says N(n) < n(n−1)p(n)/6 for n ≥ 7, the form used by Hida and Sugimoto, with strict inequality.
- Their weaker expectation N(n) ≤ n(n−1)(p(n)+1)/6 then holds for every n ≥ 0. For n ≥ 7 it follows from the theorem. For n = 2,…,6 it reads 6N(n) = 6, 24, 72, 156, 342 ≤ 6, 24, 72, 160, 360, and both sides are 0 for n = 0, 1. This corollary is not part of the Lean file.

## Verification

`verify.py` (exact integers) checks Steps 1–4 from the definition of Ψ for all partitions of n ≤ 22, reproduces the paper's Table 4, and checks (2), Steps 5–7 and the sign of (4) for n ≤ 600.

In Lean, `Swarm.Statement` uses `Nat.Partition`, its sorted list of parts and Mathlib's `Nat.Partition.conjugate`; indices start at 0, and the difference is taken in the integers.

## What remains uncertain

Only novelty. Web searches and the parts of the lookup that answered showed no earlier proof. The GitHub issue searches were partly refused by rate limits, and Zenodo, the Palomar registry and Semantic Scholar (citing papers) could not be reached. The ingredients (identity (2), the Fibonacci-type bound) are standard.

## Correction (December 25, 2026): not first

mjkang-estrella/math, 'Harada partition statistic inequality', paper of 14 November 2026, committed 19 November 2026, https://github.com/mjkang-estrella/math/commit/74ca01e0ca8c48e7d57f41a983ca7e626324a418 , proves the same inequality with the same method.

Our work was found independently and is checked in Lean, but it is not the first.

## References

1. M. Sugimoto, arXiv:2304.10708; published in Int. J. Group Theory 14 (2025), no. 4, 285–296 (published version not opened).
2. A. Hida, M. Sugimoto, *The character degree product and the conjugacy length product for finite general linear groups*, arXiv:2501.03527.
