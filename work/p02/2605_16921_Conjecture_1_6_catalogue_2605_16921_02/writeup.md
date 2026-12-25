# A mixing, ASL_d(R)-invariant, non-Poisson point process on R^d

**Source.** M. Frączyk, S. Machado, *ASL_n(Z) invariant random subsets of Z^n*, arXiv:2605.16921 (v1 read), Conjecture 1.6.

**Statement (verbatim).** "Let Λ be an ASL_d(R)-invariant point process with distribution μ. Suppose that (M(R^d), μ) is weakly mixing as an action of R^d. Then Λ is a Poisson point process."

Here M(R^d) is the space of locally finite sums of Dirac masses with the vague topology. ASL_d(R) = SL_d(R) ⋉ R^d acts on R^d by x ↦ Ax+b. The paper does not state the range of d (its discrete theorem has d ≥ 3).

**Verdict.** False in every dimension d ≥ 1. The counterexample is a simple point process (a random locally finite set) whose translation action is weakly mixing, in fact mixing. The proof is formalized in `solution.lean`, accepted by the project's checker (id `own_arXiv_2605_16921_Conjecture_1_6_39893217`, axioms propext, Classical.choice, Quot.sound).

## The process

Put n = d+1 and write vectors of R^n as (x,h) with x in R^d and h in R (the "height"). Let G = SL_n(R), Γ = SL_n(Z), and let m be the G-invariant probability measure on X = G/Γ, the space of unimodular lattices L = gZ^n. Define

  Λ(L) = { x/h : (x,h) ∈ L, 0 < h ≤ 1 } ⊂ R^d,

with L random of law m. Replacing (x,h) by the primitive vector it is a positive multiple of does not change x/h and only decreases h, so only primitive vectors are needed, and then each point is obtained exactly once.

**Theorem.** For every d ≥ 1, Λ is an ASL_d(R)-invariant simple point process, the action of R^d on it is mixing, and Λ is not a Poisson process of any intensity η ≥ 0.

## Proof

**1. Point process.** If |x/h| ≤ R and 0 < h ≤ 1 then |x| ≤ R, so only finitely many points of L contribute to a bounded set, and Λ(L) is locally finite. For B Borel, the number of points of Λ(gZ^n) in B is the sum over primitive z ∈ Z^n of the indicator that gz = (x,h) has 0 < h ≤ 1 and x/h ∈ B. This is Borel in g and right Γ-invariant, so Λ is measurable on X.

**2. Invariance.** For A ∈ SL_d(R) and b ∈ R^d let ι(A,b) ∈ G be the map (x,h) ↦ (Ax+hb, h). Then ι is a homomorphism and (Ax+hb)/h = A(x/h)+b, so Λ(ι(A,b)L) = AΛ(L)+b. Since m is G-invariant, the law of Λ is ASL_d(R)-invariant.

**3. Mixing.** The translations {ι(1,b)} form a closed non-compact subgroup of G isomorphic to R^d. G is a connected simple Lie group with finite centre (n ≥ 2) acting ergodically on (X,m). By the Howe–Moore theorem the action of every closed non-compact subgroup on (X,m) is mixing. So R^d acts on X in a mixing way, and hence on the factor Λ. Mixing implies weak mixing.

For completeness, here is the direct argument used in the formal proof. It gives mixing along u_t = ι(1, t e_1), which is already enough for ergodicity of the diagonal action on the square. Let ρ be the representation on L²(X), and let e(r), f(r) be the two opposite elementary one-parameter groups of the copy of SL_2 containing u_t = e(t). Put b_t = f(−1/t)e(t)f(−1/t), so that u_t = f(1/t) b_t f(1/t), and e(r)b_t = b_t f(−r/t²).

- As t → ∞, f(±1/t) → 1, so ρ(u_t)φ and ρ(b_t)φ have the same weak limits.
- If w is a weak limit of ρ(b_t)φ, then ρ(e(r))w is the weak limit of ρ(b_t)ρ(f(−r/t²))φ, which is again w. So w is fixed by all e(r).
- Mautner's argument: for c ≠ 0 and a ≠ 0, e(x)f(c)e(y) = D_a f(c/a) for suitable x, y, where D_a is diagonal with entries a, a^{-1} in the two coordinates. Hence ⟨ρ(D_a f(c/a))w,w⟩ = ⟨ρ(f(c))w,w⟩, and c → 0 gives ⟨ρ(D_a)w,w⟩ = |w|², so ρ(D_a)w = w. Conjugation by D_a contracts every elementary group E_{ij} with i or j in the two coordinates, so these fix w as well. Commutators give the remaining E_{ij}, so w is G-invariant.
- By ergodicity w is constant. So ⟨ρ(u_t)φ,ψ⟩ → 0 whenever ∫ψ = 0, which is mixing along u_t.

**4. Three-point property.** *Lemma.* For a, b ∈ (0,1] there are integers p, q with H = pa+qb ∈ (0,1] and qb = tH, where t ∈ [−3,−1/2] ∪ [3/2,4].

*Proof.* First let b ≤ a.
- If 3b ≥ 2a take (p,q) = (−1,2). Then H = 2b−a satisfies 0 < H ≤ b ≤ 1, and t = 2b/(2b−a) ∈ [2,4].
- If 3b < 2a, let k ≥ 1 be least with 3kb ≥ a. Then 3kb ≤ 2a: this is clear if k = 1, and if k ≥ 2 then 3(k−1)b < a gives kb ≤ 2(k−1)b < 2a/3. Take (p,q) = (1,−k). Then H = a−kb ∈ [a/3, 2a/3] and t = −kb/(a−kb) ∈ [−2,−1/2].

If b > a, exchange the roles of a and b. This replaces t by 1−t, which lies in [−3,−1] ∪ [3/2,3]. ∎

Use the maximum norm. Let e be the first unit vector, B_1 and B_2 the closed balls of radius 1/40 about 0 and e, and B_3 = B(0,10) \ (B_1 ∪ B_2).

*Claim.* If Λ(L) meets B_1 and B_2, then it meets B_3.

*Proof.* Let u, w ∈ L have heights a, b ∈ (0,1] and give points P_1 ∈ B_1, P_2 ∈ B_2. With p, q, t from the lemma, v = pu+qw ∈ L has height H ∈ (0,1], so it gives a point of Λ(L), namely (paP_1+qbP_2)/H = (1−t)P_1 + tP_2 = te + E with |E| ≤ (|1−t|+|t|)/40 ≤ 1/5. Its norm is at most 4+1/5 < 10. Its first coordinate is within 1/5 of t, hence more than 1/40 away from both 0 and 1. So the point is in B_3. ∎

**5. Λ is almost surely not empty.** For m-almost every L no non-zero vector of L has height 0 (a countable union of null conditions). The box |x_1| ≤ 2, …, |x_d| ≤ 2, |h| ≤ 1 has volume 4^d·2 > 2^{d+1}, so by Minkowski's theorem it contains a non-zero v ∈ L. Then h(v) ≠ 0, and v or −v gives a point of Λ(L).

**6. Not Poisson.** Suppose Λ is Poisson of intensity η. If η = 0 then Λ is a.s. empty, against 5. If η > 0, the sets B_1, B_2, B_3 are disjoint, bounded, and B_1, B_2 have positive volume, so

  P(Λ∩B_1 ≠ ∅, Λ∩B_2 ≠ ∅, Λ∩B_3 = ∅) = (1−e^{−η|B_1|})(1−e^{−η|B_2|})e^{−η|B_3|} > 0,

while by 4 this probability is 0. ∎

## Remarks

- For d ≥ 2 the process has collinear triples with positive probability. This is another way to see it is not Poisson.
- The window (0,1] can be replaced by other windows, e.g. [1,3]. The construction starts from a lattice in R^{d+1} on which ASL_d(R) acts without preserving a splitting R^d ⊕ R. It is therefore not one of the cut-and-project processes described in the paper, for which ASL_d(R) preserves the splitting and the R^d-action is not ergodic.
- Nothing is claimed here about Conjecture 1.5 (existence of a coupling with a cut-and-project set).

## What the Lean file proves

`Statement` is "there is d ≥ 1 for which the conjecture holds in dimension d", the weakest reading, and `solution` proves its negation, i.e. the conjecture fails for every d ≥ 1. Weak mixing is ergodicity of the diagonal translation action on the square. The law of a point process is the image of a probability measure on M(R^d). Poisson means Poisson counts with parameter η·vol(B) on Borel sets of finite volume, η ≥ 0, and independence over disjoint sets. `counterexample` gives in addition that the process is simple, so the refutation does not depend on multiple points.

The formal proof is self-contained over Mathlib. It includes finiteness of the invariant measure on SL_n(R)/SL_n(Z), by an induction on n using Minkowski's theorem, and the mixing argument in step 3 along one direction. The full mixing statement for all of R^d rests on the cited Howe–Moore theorem and is not needed for the counterexample.

## Numerical illustration

`simulate.py` checks the lemma of step 4 exactly on 3600 pairs, and samples Λ for d = 2 from 4000 Hecke lattices (p = 1000003) in a square of side 3: expected mean area/(3ζ(3)) = 2.496, sample mean 2.564, variance 2.380, P(empty) 0.093 (Poisson with the same mean: 0.082). The proof does not use it.

## Prior art and limits of the search

- Web searches by content, title and authors found no solution.
- Open Math Agents pull requests 112560 (statement), 112605 (first part read) and 248115 (read in full) concern a formal version of Conjecture 1.5 only, refuted there in dimension 1 by the empty process or a mixture of it with a random translate of Z. They do not concern Conjecture 1.6.
- Zenodo, the Palomar registry and Semantic Scholar could not be opened from this machine, and part of the GitHub search was rate limited, so an earlier solution there cannot be excluded.

## References

1. M. Frączyk, S. Machado, *ASL_n(Z) invariant random subsets of Z^n*, arXiv:2605.16921.
2. R. E. Howe, C. C. Moore, *Asymptotic properties of unitary representations*, J. Funct. Anal. 32 (1979), 72–96. (Cited from memory, not opened here.)
3. R. Rühr, Y. Smilansky, B. Weiss, *Classification and statistics of cut-and-project sets*, arXiv:2012.13299. (Cited by [1]; not read here.)
