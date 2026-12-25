# Equality in (122): extinction probability of the forest fire model with gamma = 1

**Source.** V. G. Papanicolaou, *A Probabilistic Model for Forest Fires*, arXiv:2510.05914v3, Remark 7:
"It is tempting to conjecture that (122) becomes equality whenever α + β > 1 and γ = 1."

**Verdict.** The conjecture is true. The proof below is complete, and statement and proof are formalized in
Lean 4 / Mathlib (`solution.lean`, accepted by our checker; axioms `propext`, `Classical.choice`, `Quot.sound` only).

**Novelty, stated plainly.** The argument is elementary. With γ = 1 the model is *compact directed
percolation*. In the symmetric case α = β = p the formula is equivalent to the known percolation probability
(2p−1)/p² = 1 − (1−p)²/p² (quoted as Essam's result in search extracts; we did not read the original).
Asymmetric ("biased") growth has also been studied in that literature (Essam 1989; Essam and TanlaKishani 1994;
Kearney 2002), so the general formula may well be in print there. We could not open those papers and
found no explicit statement in the extracts. What we claim is a proof of the conjecture, not priority for the formula.

## Statement

X(0,0)=1; X(j,k)=0 if j<0 or k<0. Write X^n_j = X(j,n−j), F_n = σ(X(j,k): j+k ≤ n).
Given F_n, the X^{n+1}_j (0 ≤ j ≤ n+1) are independent with P(X^{n+1}_j=1) = 0, α, β, 1 for
(X^n_{j−1}, X^n_j) = (0,0), (1,0), (0,1), (1,1). Let Y_n = Σ_j X^n_j.

**Theorem.** If 0<α,β≤1 and α+β>1, then lim P(Y_n=0) = r, where r := (1−α)(1−β)/(αβ) < 1.
Moreover, for every n and every t in (r,1), with φ(t) := (1−β+βt)(1−α+αt)/t < 1,

  r − t φ(t)^n ≤ P(Y_n=0) ≤ r.

(The brief assumes α,β<1; the paper's Remark 7 does not, and the boundary cases are covered here. If 0 < r,
the choice t=√r gives φ = 1−(√(αβ) − √((1−α)(1−β)))².)

## Proof

**1. Intervals.** Almost surely {j : X^n_j=1} is an interval of consecutive integers (possibly empty).
This holds for n=0. If level n is {a,…,b−1} with a<b, then at level n+1 the sites a+1,…,b−1 have two burnt
neighbours and are burnt (γ=1); the sites below a or above b have none and are not burnt; site a has
neighbour values (0,1) and is burnt with probability β; site b has (1,0) and is burnt with probability α.
All four outcomes are intervals. An empty level is followed by an empty level.

**2. Generating function.** By step 1 and conditional independence, for t>0,
E[t^{Y_{n+1}} | F_n] = (1−β+βt)(1−α+αt) t^{Y_n−1} on {Y_n ≥ 1}, and = 1 on {Y_n=0}.
Put p_n = P(Y_n=0) and H_n(t) = E[t^{Y_n}; Y_n ≥ 1]. Then

  p_{n+1} + H_{n+1}(t) = p_n + φ(t) H_n(t),  p_0 = 0, H_0(t) = t.  (*)

Since αβ r = (1−α)(1−β), expanding gives (1−β+βt)(1−α+αt) = t − αβ(1−t)(t−r). Hence φ<1 on (r,1),
φ ≤ 1 on (r,1], and φ(r)=1 if r>0. Also p_n ≤ p_{n+1}, because an empty level stays empty.

**3. Upper bound.** For r<t≤1, (*) and φ(t) ≤ 1 give p_{n+1}+H_{n+1}(t) ≤ p_n+H_n(t) ≤ … ≤ t. So p_n ≤ t for
all such t, and therefore p_n ≤ r.

**4. Lower bound.** Fix t in (r,1). As p_n is non-decreasing, (*) gives H_{n+1}(t) ≤ φ(t)H_n(t), so
H_n(t) ≤ t φ(t)^n. If r=0, the lower bound follows from p_n ≥ 0. If r>0, (*) at the point r says that p_n+H_n(r)
is constant, equal to H_0(r)=r; since 0<r<t, H_n(r) ≤ H_n(t), and so p_n = r − H_n(r) ≥ r − t φ(t)^n.
Letting n→∞ finishes the proof. ∎

Equivalently, Y_n is a random walk absorbed at 0 with up-probability αβ and down-probability
(1−α)(1−β), and r is its ruin probability from 1.

## Two side remarks (proved here on paper, not formalized)

* **Y_n/n for γ=1.** The paper asks whether Y_n/n converges, at least in distribution, when α+β>1. For
  γ=1 it converges almost surely to (α+β−1)·1{Y_k ≥ 1 for all k}. Indeed Y_n agrees until absorption with an
  unrestricted walk with i.i.d. bounded steps of mean αβ−(1−α)(1−β)=α+β−1, and the strong law applies. The case
  γ<1 is not addressed.
* **Inequality (134)** of the paper, E[Y_n] ≥ 1+(α+β−1)n for α+β>1, γ=1, α,β≠1, is not correct as printed.
  Its proof uses (138), Y_{n−1} ≥ 1+Σ X^{n−1}_{j−1}X^{n−1}_j, which fails when Y_{n−1}=0. The correct identity is
  E[Y_n] = 1+(α+β−1) Σ_{k<n} P(Y_k ≥ 1). For α=β=3/5, E[Y_2]=1.368, while (134) would give 1.4. The proof above
  uses neither (134) nor its corollary. The limit bound (144), lim P(Y_n=0) ≤ 2−α−β, remains true: with x=1−α, y=1−β,
  r ≤ x+y is equivalent to xy(1−x−y) ≤ (x+y)(1−x−y).

## Checks

`check.py` (output in `check_output.txt`) evolves the exact law of the full configurations in rational
arithmetic, without assuming intervals, for n ≤ 24 and five pairs (α,β). It confirms the interval property, the walk
law of Y_n, E[r^{Y_n}]=r, and the two-sided bound with t=√r (r>0). It then runs the walk to n=1500 in floating point: four pairs agree with r to 14 digits;
for the near-critical pair (1/2, 51/100) convergence is slow (0.9477 at n=1500, limit 0.9608), as φ is about 0.9999.

## Lean

`Statement` quantifies over all probability spaces (in `Type`) and all fields satisfying the paper's
definition; the conditional law (6) is stated with Mathlib's conditional expectation given F_n. The theorem
`exists_isForestFire` in the same file shows that such fields exist for all α,β,γ in [0,1], so the statement is
not vacuous.

## Prior-art search and its limits

* The tracker and recent-arXiv parts of the lookup, and web searches by title, author and content, found no
  proof of the conjecture.
* GitHub: the search for repositories naming 2510.05914 answered once and found nothing; the searches of issues
  and pull requests were rate-limited on every attempt. Zenodo, the Palomar registry and Semantic Scholar are
  blocked here and were not searched.

## References

1. V. G. Papanicolaou, A Probabilistic Model for Forest Fires, arXiv:2510.05914v3. Read: the model, Section 5.1.
2. J. W. Essam, Directed compact percolation: cluster size and hyperscaling, J. Phys. A 22 (1989) 4927. Extracts only.
3. J. W. Essam, D. TanlaKishani, Directed compact percolation near a wall: I. Biased growth, J. Phys. A (1994). Cited title only.
4. M. J. Kearney, Staircase polygons, scaling functions and asymmetric compact directed percolation, J. Phys. A (2002). Extract only.
