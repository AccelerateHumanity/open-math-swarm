# Correctness check: Homogeneous.countablyMonolithicSpace_card_lt (partial claim)

Verdict: NOT REFUTED. The mathematics holds; one sentence about Open Math Agents is imprecise. The target stays open.
Checked by hand. Nothing here was compiled in Lean; there is no finite data to recompute.

## Steps re-derived
- Formal statement: X : Type, T2, compact, homogeneous, closures of countable sets metrizable, conclusion #X <= c.
  The write-up's reading matches. The empty space is harmless. All products used are countable, so they stay in Type.
- 15 => 16: first countable compact Hausdorff has at most c points (Arhangel'skii). Correct.
- 16 => 15 if c < 2^{omega_1}: if X is not first countable, homogeneity makes every character uncountable, so
  Cech-Pospisil gives |X| >= 2^{omega_1} > c. Correct.
- Towers => counterexample: P = prod X_i, Z = prod X_{i+1}. The product of the e_i gives Z = P x Z, y' -> (x, y').
  So P = X_0 x Z = X_0 x P x Z = P x P with y -> (x,y). If e(x) = (y,x) and f(y) = (x,y), f^{-1} swap e sends x to y.
  P is omega-monolithic (cl D is inside a countable product of metrizable closures) and contains a copy of X_0. Correct.
- Counterexample => towers: Z = Y^omega is homogeneous, compact, omega-monolithic, Z = Z x Z via e. With
  h(y) = e^{-1}(x,y), e h sends y to (x,y), so Z absorbs Z; |Z| >= |Y| > c. Correct.
- Section A (countable tightness implies first countable): the recursion works because F inside the metrizable K_a would
  give a relative G_delta point, hence a G_delta point of X; the final compactness contradiction is valid.
- Section D: the recursive choice of x_b and the embedded copy of 2^{omega_1} are correct.
- Section E: the count (at most w^omega sequences of clopen sets, fewer than k excluded points) and the contradiction
  are correct; so is the CH example.

## Imprecision, not affecting the mathematics
"Open Math Agents settles only the separable case" understates the cited file ...R1.H2.R1.lean. Its text also proves,
without separability, that the bound holds for sequential spaces with a dense set of size <= c (sequential_dense_bound),
and when the sequential closure of a set of size <= c has nonempty interior (locally_approximated). The separable case
is the only posted *subgoal* with a proof file. Section A already covers the sequential case, without the density bound.
Suggested wording: "the only subgoal with a posted proof is the separable case".

The equivalence with absorption towers is a reformulation: it does not by itself make the problem easier.

## Sources
Read: the Lean file (same on the fc-main clone), the write-up, the two cited reductions, the R1.H1 proof, and the
absorption part of the proof for Problem 14 (all read, not compiled).
Seen only as search extracts: surveys and papers on homogeneous compacta; none showed a resolution of Problem 16.
Not opened: Arhangel'skii 2013, Zenodo, Palomar; GitHub issue search was rate-limited. No claim of novelty is supported.
