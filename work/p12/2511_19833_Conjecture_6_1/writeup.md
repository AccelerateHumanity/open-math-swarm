# Conjecture 6.1 of "Average-Rare Order Ideals in Functional Preorders"

**Source.** M. Hachimori, K. Kashiwabara, arXiv:2511.19833v1, Section 6, Conjecture 6.1.

**Statement.** Let C be an intersection-closed family on a finite ground set V that contains the empty
set and admits a rooted-set representation in which every element of V is the root of at most one
rooted set. Then C is average-rare.

Conventions of the paper: a rooted set is a pair (A, r) with A ⊆ V and r ∉ A; a family of rooted sets
represents C if C = {F ⊆ V : A ⊆ F implies r ∈ F for every (A, r)}; C is average-rare if
(1/|V|) Σ_u deg(u)/|C| ≤ 1/2, equivalently 2 Σ_{F∈C} |F| ≤ |C| |V|. (That V ∈ C is automatic.)

**Verdict.** True; complete proof below, also accepted in Lean 4 (`solution.lean`).
The paper proves the case in which all stems are singletons.

**Consequence.** Some element of V (V nonempty) lies in at most half of the members of C, so Frankl's
conjecture holds for this class, which the paper also lists as open.

## Proof

**1. Reformulation.** If (A, r) is a rooted set of the representation then A ≠ ∅, because ∅ ∈ C.
Define a digraph on V, loops allowed: if v is the root of (A, v), the out-neighbourhood N(v) is A; if v
is the root of nothing, N(v) = V (so v has a loop). Then N(v) ≠ ∅ for all v, and v ∉ N(v) if v is a root.
Call S ⊆ V *good* if N(v) ∩ S ≠ ∅ for every v ∈ S.
For S = V \ F, the condition "A ⊆ F implies r ∈ F" says "r ∈ S implies A ∩ S ≠ ∅". Elements that are
roots of nothing impose no condition on either side. Since each v is the root of at most one rooted
set, F ∈ C if and only if V \ F is good. So we must show, over good sets S,

    Σ_S |V \ S| ≤ Σ_S |S|.                                                        (*)

**2. Reduction to an injection.** The left side of (*) counts pairs (S, v) with S good, v ∉ S; the right
side counts pairs (T, p) with T good, p ∈ T. The map (S, v) → (S ∪ {v}, v) is a bijection from the
left pairs with S ∪ {v} good to the right pairs with T \ {p} good. It remains to inject

- X = {(S, v) : S good, v ∉ S, S ∪ {v} not good} into
- Y = {(T, p) : T good, p ∈ T, T \ {p} not good}.

**3. The greedy walk.** Let (S, v) ∈ X. As S is good, N(v) ∩ (S ∪ {v}) = ∅. Start with p_0 = v. Given
distinct p_0, ..., p_j outside S, put W_j = {p_0, ..., p_j}. If N(p_j) ∩ (S ∪ W_j) ≠ ∅, stop with m = j.
Otherwise choose any p_{j+1} ∈ N(p_j), which is a new vertex outside S. As V is finite the walk stops.
Let W = W_m, T = S ∪ W, p = p_m, and send (S, v) to (T, p). Then:

- (a) m ≥ 1, i.e. p ≠ v, since N(v) ∩ (S ∪ {v}) = ∅.
- (b) For j < m, p_{j+1} ∈ N(p_j) and N(p_j) ∩ (S ∪ W_j) = ∅.
- (c) T is good: elements of S have an out-neighbour in S, p_j (j < m) has p_{j+1}, and p_m has one in
  S ∪ W by the stopping rule.
- (d) S is the largest good subset of T \ {p}. It is a good subset, as p ∉ S. Let S' ⊆ T \ {p} be good
  and suppose S' meets W; let j be the largest index with p_j ∈ S'. Then j < m and S' ⊆ S ∪ W_j, so
  N(p_j) ∩ S' = ∅ by (b), contradicting that S' is good. Hence S' ⊆ S.
- (e) T \ {p} is not good: otherwise T \ {p} ⊆ S by (d), but v ∈ T \ {p} by (a) and v ∉ S.

So (T, p) ∈ Y.

**4. Injectivity.** Given (T, p), the set S is determined by (d), hence so is W = T \ S. In W, the vertex
v = p_0 is the only one with no in-arc from W \ {p}: for j < m, v ∉ N(p_j) by (b) as p_0 ∈ W_j, while
each p_{j+1} with j < m has the in-arc from p_j, and p_j ≠ p. So v is determined too. This proves (*).

Finally Σ|S| + Σ|V \ S| = |C||V|, and Σ_{F∈C} |F| = Σ_S |V \ S|, so 2 Σ_{F∈C} |F| ≤ |C||V|. ∎

## Verification

- `solution.lean`: statement and full proof (Lean 4 with Mathlib), accepted by the project's checker with
  axioms propext, Classical.choice, Quot.sound only. Checker id
  `own_arXiv_2511_19833_Conjecture_6_1_a90423ee`. There average-rarity is stated literally as the
  average of deg(u)/|C| over V being at most 1/2, in the rationals.
- `check.py`: tests the inequality, the reformulation and the injection (image in Y, injective) on all
  4165 systems with |V| ≤ 4 and on 10000 random ones with 5 ≤ |V| ≤ 9. No failures.

## Prior art and what remains uncertain

No earlier proof was found with web searches and GitHub searches. The repository
grandchallenge/MATHSOLVE names the paper, but a text search of it shows only the functional-preorder
theorem and ideal families. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and
several GitHub queries were rate-limited, so novelty is not certain. Of arXiv:2608.25147 only the
abstract and a keyword search were used: it concerns union-closed families of height at most four, not
this statement.

## References

- M. Hachimori, K. Kashiwabara, Average-Rare Order Ideals in Functional Preorders, arXiv:2511.19833.
- M. Hachimori, K. Kashiwabara, On the averaging problem of ideal families related to Frankl's
  conjecture with formal proof by Lean 4, arXiv:2504.13454 (cited through the paper above).
- C. Tian, Frankl's union-closed sets conjecture: height four and structural reductions at height five,
  arXiv:2608.25147.
