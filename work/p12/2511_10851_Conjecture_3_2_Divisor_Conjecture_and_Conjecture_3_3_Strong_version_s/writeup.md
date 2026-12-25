# The (α,β)-Divisor Conjecture of Umans and Wang: the challenge "α < 1 − β is achievable"

**Source.** C. Umans and S. Wang, *A number-theoretic conjecture implying faster algorithms
for polynomial factorization and integer factorization*, arXiv:2511.10851v1 (2025),
Section 3: Definition 3.1, Conjecture 3.2 ((α,β)-Divisor Conjecture), Conjecture 3.3 (Strong
(α,β)-Divisor Conjecture), Proposition 3.4, and the paragraph after Conjecture 3.2.

**Verdict.** `ill_posed` for the question as singled out ("is any pair with α < 1 − β
achievable?"): read literally it is **true, by an elementary construction**, and the paper
itself notes the facts that make it true two paragraphs later. A Lean proof of exactly this
statement, for Conjecture 3.2 and for the Strong Conjecture 3.3 simultaneously, was accepted
by the checker (`solution.lean`, id `own_arXiv_2511_10851_Conjecture_3_2_Conje_38ff515c`).
The mathematically intended problem — α < 1 − β **with β < 1/2** — is untouched and remains
open; Section 4 below records a rigorous barrier showing that the attack suggested by the
recent refutation of the arithmetic-progression version (He–Sahai, arXiv:2608.06681) cannot
settle it.

---

## 1. The exact statements

**Definition 3.1 (verbatim).** A set `A` of positive integers satisfies the *n-divisor
property* if for all `i ∈ {1,…,n}` there exists `a ∈ A` such that `i | a`.

**Conjecture 3.2 (verbatim).** For infinitely many `n` there exist subsets `S, T ⊆ Z₊` such
that the set of pairwise differences `A = {s − t | s ∈ S, t ∈ T}` satisfies the n-divisor
property, and (1) all elements of `S, T` have magnitude at most `exp(n^α)`, (2) `|S|,|T| ≤ n^β`.

**Conjecture 3.3** adds (3): there exist `c, c' ≤ n^{o(1)}` with `S = S₁+⋯+S_c`,
`T = T₁+⋯+T_{c'}`, the `S_i, T_j` arithmetic progressions.

**The challenge (verbatim, after Conjecture 3.2).** "Expressing the argument above in terms
of α, β yields the constraint α ≥ 1 − 2β; we do not know if α = 1 − 2β is achievable. In
fact, we do not even know if α < 1 − β is achievable (whereas α = 1 − β + o(1) is easy …).
Achieving α < 1 − β is an important challenge that forces one to make use of both sets S, T."

Two conventions have to be fixed before anything can be proved.

* *Zero differences.* Definition 3.1 is stated for sets of **positive** integers. If `0` were
  an admissible witness the conjectures would be vacuous (`S = T = {1}`, every `i` divides
  `0`). So only positive differences count as witnesses. This is exactly Remark 4.1 of
  He–Sahai. The paper's own Proposition 3.4 produces `S, T` whose difference set also
  contains negative numbers, so "A = {s − t}" is to be read as "the positive differences are
  available as witnesses", not "all differences are positive". The construction below
  satisfies **both** readings (its `S` and `T` are separated: `min S > max T`), so nothing
  here depends on the choice.
* *Floors.* `|S| ≤ n^β` and `exp(n^α)` are used literally below (no `n^{o(1)}` slack is
  needed).

## 2. The literal challenge is true: (α,β) = (1/4, 1/2)

**Theorem 1.** Let `m ≥ 6250`, `n = m⁴`, and put

```
S = { i·m² + 1 : 1 ≤ i ≤ m² },      T = { 1, 2, …, m² }.
```

Then
1. every `v ∈ {1,…,n}` is a positive pairwise difference `s − t` with `s ∈ S, t ∈ T`; hence
   `{1,…,n} ⊆ S − T` and the difference set has the n-divisor property;
2. `|S| = |T| = m² = n^{1/2}`;
3. all elements of `S ∪ T` are positive and at most `n + 1 ≤ exp(n^{1/4})`;
4. `S` and `T` are single arithmetic progressions (`c = c' = 1 ≤ n^{o(1)}`).

Consequently Conjecture 3.2 **and** Conjecture 3.3 hold with `α = 1/4`, `β = 1/2`, and
`α = 1/4 < 1/2 = 1 − β`.

*Proof.* (1) Given `1 ≤ v ≤ m⁴` write `v − 1 = m²q + r` with `0 ≤ r < m²`. Since
`v − 1 ≤ m⁴ − 1 = m²·m² − 1` we get `q < m²`, so `s = (q+1)m² + 1 ∈ S`, and `r < m²` gives
`t = m² − r ∈ {1,…,m²} = T`; then `s − t = m²q + m² + 1 − m² + r = m²q + r + 1 = v`. Every
`i ≤ n` divides the element `i` of the difference set. (2) The map `i ↦ i·m²+1` is injective.
(3) The largest element is `m²·m² + 1 = m⁴ + 1`, and
`exp(m) = exp(m/5)^5 ≥ (m/5 + 1)^5 ≥ m⁵/3125 ≥ 2m⁴ ≥ m⁴ + 1` for `m ≥ 6250`, while
`n^{1/4} = m`. (4) Clear. Also `min S = m² + 1 > m² = max T`, so all `|S||T|` differences are
positive. ∎

This is a fully formal, machine-checked statement: `solution.lean` contains the definitions,
both conjectures (with "for infinitely many n" and with `c, c' ≤ n^{o(1)}` spelled out as
`∀ ε > 0, eventually c ≤ n^ε`), the `Statement`

```lean
def Statement : Prop :=
  (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α < 1 - β ∧ DivisorConjecture α β) ∧
  (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α < 1 - β ∧ StrongDivisorConjecture α β)
```

and `theorem solution : Statement`, accepted by the checker with only the standard axioms.

**Why this is a flaw in the challenge, not a solution of the conjecture.** Two paragraphs
after the sentence quoted above, the paper says: "Indeed the set `A = {1,…,n}` trivially
satisfies the n-divisor property, and via the above proposition the Strong (α,β)-Divisor
Conjecture is true for all `α > 0` and `β = 1/2`." Since `1 − β = 1/2 > α` for small `α`,
that remark already contradicts the literal claim that "we do not even know if α < 1 − β is
achievable". Theorem 1 is just the clean, self-contained version of it (Proposition 3.4
applied to `A = {1,…,n}` has off-by-one problems with `|S|,|T| ≤ n^β` which the choice
`n = m⁴` removes). The intended question is therefore

> **Open problem (intended form).** Is `α < 1 − β` achievable with `β < 1/2`?

equivalently: is any pair with `α, β < 1/2` achievable — which is precisely the threshold at
which the paper's framework beats the exponent 3/2 of Kedlaya–Umans. For `β = 1/2` the whole
problem collapses, and for `β > 1/2` it collapses a fortiori. Any formal statement of the
challenge must carry the constraint `β < 1/2`.

## 3. Status of the intended problem

* `α ≥ 1 − 2β` is forced (product of primes `≤ n` has magnitude `exp(n(1−o(1)))` and divides
  `∏_{a∈A} a`, with `|A| ≤ n^{2β}` elements of size `≤ exp(n^α)`).
* `α = 1 − β + o(1)` is easy (block products, `T = {0}`).
* The arithmetic-progression version (`A` itself an AP) is **false** for `α < 1/2`,
  `β < 3/8` (He–Sahai, arXiv:2608.06681, Theorem 1.1 and Corollary 1.2: an n-divisor AP of
  height `H` with `log H = o(√n)` has length `≥ (√(8/27) − o(1))·n^{3/4}/√log n`). That paper
  states explicitly that it does not touch the higher-rank Strong Conjecture.
* Nothing is known for difference sets in the region `1 − 2β ≤ α`, `β < 1/2`. In particular
  `(α,β) = (1/3,1/3)` is open.

## 4. A barrier: the He–Sahai band/incidence method cannot reach rank ≥ 2

This answers the natural plan "redo the semiprime-band incidence count for `A = S − T`".

Write `x = √n`, fix `0 < a < b ≤ 1`, let `P` be the primes in `[ax, bx]` (minus the few
dividing the common differences), `v = |P| = (b−a+o(1))x/log x`, and for `a ∈ A` let
`B_a = {p ∈ P : p | a}`. The method uses exactly three facts: every pair `{p,q} ⊆ P` is
covered (because `pq ≤ b²n ≤ n`); `|B_a| ≤ k := log H/log(ax)`; and a bound `∆` on the point
degrees `deg(p) = #{a ∈ A : p | a}`. The de Bruijn–Erdős-type step (Lemma 2.1 of He–Sahai)
then yields `v ≤ ∆(∆−1)+1`.

*Consistency check of the framework.* For a single AP of length `L = n^{2β}`,
`∆ ≤ 1 + L/(ax) ≈ n^{2β−1/2}`, and `v ≤ ∆²` gives `1/2 ≤ 4β − 1`, i.e. `β ≥ 3/8`, and
`L ≥ ax√v ≈ n^{3/4}/√log n` — exactly He–Sahai's Theorem 1.1 and Corollary 1.2.

*The barrier.* For `A = S − T` with `|S|,|T| ≤ m = n^β`, the degree of a prime is
`#{a ∈ A : p | a} ≤ |S||T| = m²`, and this is attained (take all of `S ∪ T` in one residue
class mod `p`). Even granting the optimistic bound `∆ ≤ m` and the strongest conceivable
incidence conclusion `v ≤ ∆²`, one obtains only

  `(b−a+o(1))·√n/log n ≤ m² = n^{2β}`,  i.e. `β ≥ 1/4 − o(1)`.

But `β ≤ 1/4` already forces `α ≥ 1 − 2β ≥ 1/2`, whereas the method requires
`log H = o(√n)`, i.e. `α < 1/2`. **The two ranges are disjoint**: in the whole region where
Conjecture 3.2/3.3 is not already excluded by the primorial bound and where the band method
applies, its strongest possible conclusion is vacuous. The same computation applies to
Conjecture 3.3 with GAPs of rank `R ≥ 2`: for a GAP of size `N = n^{2β}` with longest side
`L_max`, the degree is only bounded by `≈ N/L_max`, and the conclusion `v ≤ (N/L_max)²` is
useful only when `L_max ≳ N·n^{−1/4}` — i.e. only for GAPs that are within `n^{1/4}` of being
a single arithmetic progression. A balanced rank-2 GAP (`L_max = N^{1/2}`, which is what
`S − T` with `|S| = |T|` gives) again yields only `β ≥ 1/4`.

Moreover the key rigidity of rank 1 genuinely fails at rank 2: for an AP, two terms both
divisible by `pq` force `pq | (i−j)c`, hence `pq | i−j`, hence `i = j` — this is what makes
the blocks pairwise intersect in at most one point. For `A = S − T` the corresponding
relation is `pq | (s−s') − (t−t')`, whose right-hand side has magnitude up to `2H ≫ n`, so no
contradiction follows. (He–Sahai make the same remark, Remark 4.2; the computation above
quantifies it and shows that no repair of the incidence step, however strong, can help.)

*Counting is tight at (1/3,1/3).* At `α = β = 1/3` the elementary constraints are satisfiable
with only a constant factor of room: `v ≈ (b−a)n^{1/2}/log n`, `k ≈ 2n^{1/3}/log n`,
`|A| = n^{2/3}`, and pair covering needs `|A|k² ≳ v²` (`n^{4/3} ≳ n`, ample) and `∆k ≳ v`
(`n^{1/6}·n^{1/3} ≈ n^{1/2}`, tight up to constants). Abstract set systems with these
parameters exist (affine planes of order `k` realize `v = k²`, `v²/k² ` blocks, degree
`k+1`). So no refutation at `(1/3,1/3)` can come from counting prime factors alone; it would
have to use genuinely arithmetic information about `S − T`.

## 5. Numerical experiment: does the difference structure cost anything?

`small_cases.cpp` computes, exactly, for small `n`:

* `free_k(n)` = the least possible `max A` over sets `A` of at most `k` positive integers with
  the n-divisor property (reduction: it suffices to cover the maximal elements `(n/2, n]`, and
  for a fixed assignment the cheapest element is the lcm of its class);
* `diff22(n)` = the least possible `max(S ∪ T)` over `S = {s₁,s₂}`, `T = {t₁,t₂}` whose
  difference set has the n-divisor property (least positive CRT solution per assignment,
  searched over all common differences up to 6000).

```
  n  |M|   free2   free4  diff22   log diff/log free4   log diff/log free2
 11   6     280      40      40          1.0000               0.6547
 12   6     360      40      40          1.0000               0.6267
 13   7     910      72      72          1.0000               0.6277
 14   7     910      72      72          1.0000               0.6277
 15   8    1260      90     110          1.0446               0.6584
 16   8    1680     112     117          1.0093               0.6412
 17   9    5040     153     224          1.0758               0.6348
 18   9    5040     180     224          1.0421               0.6348
```

So `2 + 2` numbers producing `4` differences do essentially as well as `4` unconstrained
numbers (`log diff / log free4 ∈ [1, 1.08]`) and far better than `2` unconstrained numbers
(`≈ 0.63`). This is weak evidence — tiny `n`, `m = 2` only — but it points the same way as the
barrier of Section 4: the difference-set restriction is not visibly expensive, so the honest
expectation is that `α < 1 − β` with `β < 1/2` is achievable and that a refutation, if any,
must be arithmetic rather than combinatorial.

## 6. What remains uncertain

* The intended problem (`α < 1 − β`, `β < 1/2`; in particular `(1/3,1/3)`) is **open**. Nothing
  here is evidence for or against it beyond the heuristics in Sections 4–5.
* Section 4 is a barrier for one family of arguments (band + incidence counting), not a proof
  that no refutation exists. The degree bound `∆ ≤ m²` is sharp only in the worst case; a
  refutation that *derives* a better degree bound from arithmetic input is not excluded.
* The verdict `ill_posed` concerns the challenge **as isolated**. It is not a claim that the
  authors were unaware that `β = 1/2` is trivial — they say so themselves; the point is that
  the quoted sentence, taken at face value (and as handed to us), is false, so every formal
  rendering of the challenge must include `β < 1/2`.

## 7. Files

* `solution.lean` — Lean 4 / Mathlib; statement of Definition 3.1, Conjecture 3.2,
  Conjecture 3.3 and the challenge, with the proof of Theorem 1. Accepted: `PASS
  id=own_arXiv_2511_10851_Conjecture_3_2_Conje_38ff515c`, axioms `propext`,
  `Classical.choice`, `Quot.sound`.
* `small_cases.cpp`, `small_cases.out` — the exact small-case search of Section 5.

## 8. References

1. C. Umans, S. Wang. *A number-theoretic conjecture implying faster algorithms for
   polynomial factorization and integer factorization.* arXiv:2511.10851v1 (2025). (Read in
   full from the arXiv bulk copy.)
2. X. He, A. Sahai. *Refuting a Conjecture of Umans and Wang on Arithmetic-Progression
   Divisor Covers.* arXiv:2608.06681v1, 7 August 2026. (Read in full. Refutes the
   one-dimensional AP version only, for `α < 1/2`, `β < 3/8`.)
3. N. G. de Bruijn, P. Erdős. *On a combinatorial problem.* Indag. Math. 10 (1948), 421–423.
4. K. S. Kedlaya, C. Umans. *Fast polynomial factorization and modular composition.* SIAM J.
   Comput. 40 (2011). (Context: the exponent 3/2 that the programme aims to beat.)

**Prior-art searches.** `cloud/prior.py --arxiv 2511.10851` with five phrasings: trackers —
nothing; GitHub issues/repositories — rate-limited (not searched); Zenodo, the Palomar
registry and Semantic Scholar — blocked on this machine (not searched). Web searches for the
conjecture together with *proved / solved / counterexample / refuted*, for the higher-rank
version, and for a construction with `α < 1 − β` returned only items 1 and 2 above. Items 1
and 2 were fetched and read in full as text; all web results were seen only as search
extracts.
