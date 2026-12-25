# Khurana–Lam, Question 8.2: stable range one is not detected modulo prime ideals

**Source.** D. Khurana, T. Y. Lam, *Ring Elements of Stable Range One*, arXiv:2404.13251v1, §8, Question 8.2.

**Definition.** R is an associative ring with 1. An element a of R has (right) stable range one, sr_R(a) = 1,
if for every t in R with aR + tR = R there is b in R with a + tb a unit of R.

**Question 8.2.** "If a ring element a ∈ R is such that its images a + P have stable range one in R/P for
every prime ideal P ⊂ R, does it follow that sr_R(a) = 1?"

**Verdict.** No, already for a commutative ring: R = C([0,1], ℝ), a(x) = cos(πx).
The argument is complete and is checked in Lean (`solution.lean`, theorem `Swarm.solution : ¬ Statement`,
id `own_arXiv_2404_13251_Question_8_2_4c62abb7`, axioms propext, Classical.choice, Quot.sound only).

## Proof

**Step 1. For every topological space X and every prime ideal P of C(X, ℝ), each f in C(X, ℝ)/P has the
property that f or 1 − f is a unit (so the quotient is local).**
For g in C(X, ℝ) put g* = max(g, 1/3). It is continuous and at least 1/3, hence a unit. Lift f to C(X, ℝ). Then

    (f* − f) · ((1 − f)* − (1 − f)) = 0,

because the first factor vanishes where f ≥ 1/3, and the second where 1 − f ≥ 1/3, i.e. f ≤ 2/3;
these two sets cover X. As P is prime, one factor lies in P. So f ≡ f* or 1 − f ≡ (1 − f)* modulo P,
and f or 1 − f is a unit modulo P.

**Step 2. In a commutative ring S where f or 1 − f is a unit for every f, every element a has stable range one.**
Let ax + ty = 1. If ax is a unit, so is a, and b = 0 works. Otherwise 1 − ax = ty is a unit; let v be its
inverse and b = yv(1 − a). Then a + tb = a + (1 − a) = 1.

So every element of C(X, ℝ) satisfies the hypothesis of Question 8.2, for every space X.

**Step 3. a = cos(πx) does not have stable range one in R = C([0,1], ℝ).**
Let t = sin(πx). Since a·a + t·t = 1, aR + tR = R. For any b in R, the function a + tb takes the value 1
at 0 and −1 at 1, so by the intermediate value theorem it has a zero and is not a unit. ∎

## Lean statement

`HasStableRangeOne` is the definition above (aR + tR = R is written as ax + ty = 1 for some x, y).
`Statement` quantifies over all rings in `Type`, not only commutative ones. Prime ideals are proper two-sided
ideals P such that aRb ⊆ P implies a ∈ P or b ∈ P, and R/P is Mathlib's quotient by the
ring congruence of P. The only computer verification is the Lean proof; no numerical search was needed.

## What is and is not new

The ingredients are standard. That each prime of C(X) lies in a unique maximal ideal is classical.
That C([0,1], ℝ) does not have stable range one is well known: by a theorem of Vaserstein
(cited here through Romaniv), sr C(X, ℝ) = 1 exactly when X is strongly zero-dimensional. The same
intermediate value argument appears in O. Romaniv, arXiv:2612.09557, Theorem 2.1, for a different question.
Khurana and Lam themselves discuss stable range one elements of C(X) in Example 2.5E.
What we did not find anywhere is the combination of these facts as an answer to Question 8.2.

## What remains uncertain

Only priority, not correctness.
- Web searches and the local tracker copies showed no earlier answer.
- GitHub search was largely unavailable (rate limit): one query returned nothing, the others gave no answer.
- Zenodo, the Palomar registry and Semantic Scholar (hence the list of citing papers) could not be opened.
- arXiv:2612.21484, *Unit-central rings with stable range one*, was seen only as a title and a search
  extract. The extract concerns commutativity of unit-central rings.
- E. Ghashghaei's description of the stable range one elements of C(X), cited in the source as [Gh], was not read.

The question remains meaningful under extra hypotheses on R or a; nothing is claimed about that here.

## References

- D. Khurana, T. Y. Lam, *Ring Elements of Stable Range One*, arXiv:2404.13251.
- O. Romaniv, *Clear rings, unit-regular stable range one, and Peirce–Schur decompositions*, arXiv:2612.09557.
- J. W. Fisher, R. L. Snider, 1974 (reference [FS] of the source; the strongly π-regular analogue; not read).
