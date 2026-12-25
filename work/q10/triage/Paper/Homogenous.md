# Paper/Homogenous.lean (Arhangel'skii 2013, Problems 13-17)

None of Problems 13, 15, 16 is resolved here. Below: status, and elementary rigorous partial results on 15 and 16.
All arguments were checked by hand only; nothing below is checked in Lean. Some of it may be folklore.
"Compact" includes Hausdorff. "Monolithic" below always means omega-monolithic
(closures of countable sets are metrizable). c is the continuum, w is weight.

## Status of the five statements

* 14 `homogeneousSpace_exists_surjective`: Lean proof posted in Open Math Agents,
  https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Homogeneous.homogeneousSpace_exists_surjective.lean
  (no review verdict there yet). The source was read here, not compiled.
* 17 `monolithicSpace_exists_nhds_generated_countable`: Lean disproof in ZFC, credited in the file to @shakayami,
  https://github.com/lefttosolve2/open-math-agents/pull/135009 (reviewed there as faithful).
* 13, 15, 16: only case splits are posted there (first-countable case of 13, separable case of 15 and 16);
  the main cases are marked open.

The formal statements of 13, 15, 16 match the source questions; no edge-case flaw was found.

## A. A counterexample to 15 must have uncountable tightness

Claim. A homogeneous monolithic compact X of countable tightness is first countable.

Proof. In a compact space a point has countable character iff it is G_delta. By homogeneity it is enough to find
one G_delta point (X nonempty). Suppose there is none. Build, for a < omega_1, points x_a and nonempty closed
G_delta sets F_a, decreasing, with x_a in F_a and F_a disjoint from K_a = cl{x_b : b < a}. At step a let F be the
intersection of the F_b, b < a (F = X for a = 0); it is a nonempty closed G_delta by compactness. F is not contained
in K_a: K_a is compact metrizable, so if F were inside it then F would have a relative G_delta point, which is
G_delta in X. So pick z in F \ K_a and a closed G_delta set F_a with z in F_a, F_a inside F \ K_a. Put x_a = z.
Let K be the union of the K_a. By countable tightness K = cl{x_a : a < omega_1}, so K is compact. The sets
K ∩ F_a are closed, decreasing and nonempty (x_a is in it), so some z lies in K and in all F_a. But z is in some
K_a, and F_a misses K_a. Contradiction.

## B. Relation between 15 and 16

* 15 implies 16 in ZFC: a first countable compact space has at most c points (Arhangel'skii 1969).
* If c < 2^{omega_1}, then 16 implies 15: a homogeneous compact space that is not first countable has no point of
  countable character, so it has at least 2^{omega_1} > c points (Cech-Pospisil).

So 15 and 16 are equivalent whenever c < 2^{omega_1}, in particular under CH.

## C. Exact reformulation: absorption towers

Say Y absorbs X if for all x in X, y in Y there is a homeomorphism e : Y -> X x Y with e(y) = (x,y).
(This notion and the implication (2) => (1) without monolithicity are from the Open Math Agents proof of 14.)

Claim. The following are equivalent.
(1) There is a homogeneous monolithic compact space that is not first countable (15 is false).
(2) There are nonempty monolithic compact spaces X_0, X_1, ... such that X_{i+1} absorbs X_i for all i and
    X_0 is not first countable.
The same holds for 16 with "not first countable" replaced by "of cardinality > c".

Proof. (2) => (1). Let P be the product of the X_i and Z the product of the X_{i+1}, so P = X_0 x Z. Given x, y in P
take e_i : X_{i+1} -> X_i x X_{i+1} with y_{i+1} -> (x_i, y_{i+1}). Together they give Z = P x Z, sending
(y_{i+1})_i to (x, (y_{i+1})_i), hence P = X_0 x Z = X_0 x P x Z = P x P sending y to (x,y). So P absorbs P. Given
x, y take e with e(x) = (y,x) and f with f(y) = (x,y); then f^{-1} o swap o e is a homeomorphism of P with x -> y.
P is monolithic: for countable D in P, cl D lies in the product of the cl(pr_i D), countably many metrizable spaces.
P contains a copy of X_0, so it is not first countable (resp. has more than c points).
(1) => (2). Let Y be as in (1) and Z = Y^omega. Z is homogeneous, compact, monolithic, contains Y, and there is a
homeomorphism e : Z -> Z x Z. Given x, y choose a homeomorphism h of Z with h(y) = e^{-1}(x,y); then e o h sends y to
(x,y). So Z absorbs Z; take X_i = Z for all i.

So a disproof of 15 needs only this: a class of monolithic compacta, containing one that is not first countable,
in which every member is absorbed by some member.

## D. Why the construction used for 14 does not transfer directly

There the absorbing space consists of functions f : V -> K satisfying pairwise clopen constraints. Let K be compact,
p_a in K for a in V, T(a,b) clopen in K with p_a not in T(a,b), and let B be the set of all f such that no pair
a != b has f(a) in T(a,b) and f(b) in T(b,a) (some pairs may be exempt).

Claim. If p_a is not G_delta in K for uncountably many a, then B contains a copy of 2^{omega_1}; so B is not monolithic.

Proof. Take such indices in a sequence of type omega_1. By recursion pick x_b != p_b outside the union of the T(b,a),
a < b. This is possible: otherwise K \ {p_b} would be a countable union of closed sets, and p_b would be G_delta.
All f with f(a) in {p_a, x_a} on the sequence and f = p elsewhere are in B, because for a < b the condition
f(b) in T(b,a) fails. They form a copy of 2^{omega_1}, which is separable and not metrizable.

(The construction for 14 also has vertices with "mask" restrictions; the claim applies to its root vertices.)
Hence constraints that stay satisfied when values are reset to the default point cannot work. One needs constraints
where activating a coordinate forces earlier values, as in the tree of chains used for 17.

## E. A restriction on factors

Let A(k) be the one-point compactification of the discrete space of infinite cardinality k.

Claim. If Y is a homogeneous compact space homeomorphic to A(k) x R with R nonempty, then w(Y)^omega > k.

Proof. Suppose k >= m = w(Y)^omega. Fix a base of size w(Y) closed under finite unions; it contains every clopen set.
List all sequences of clopen sets as (c^a_n)_n, a < m. Build closed nonempty F_a, decreasing, F_0 = Y, with
intersections at limits: if some clopen W meets F_a and misses c^a_n for infinitely many n, let F_{a+1} be F_a ∩ W
for one such W, else F_{a+1} = F_a. Pick p in all F_a. By homogeneity there is a homeomorphism Y -> A(k) x R with
p -> (infinity, r). Let phi be its first coordinate. For distinct isolated points i_0, i_1, ... of A(k) the sequence
c_n = phi^{-1}(i_n) is c^a for some a < m. F_a is the intersection of at most |a| < k clopen sets containing p, and
each contains (i, r) for all but finitely many i. As k is uncountable, some i other than all i_n has (i,r) in F_a:
fewer than k points i are excluded (|a|·omega + omega < k). So W = phi^{-1}(i) meets F_a and misses all c_n. Hence
F_{a+1} = F_a ∩ W' for a clopen W' that misses infinitely many c_n. But p is in W' and (i_n, r) -> p, so W' meets
c_n for all but finitely many n. Contradiction.

Example: under CH no homogeneous compact space of weight omega_1 has A(omega_1) as a topological factor. So a
tower as in C that starts from A(omega_1) must, under CH, have product of weight at least omega_2.

## What remains

13, 15 and 16 are open as far as the sources reachable here show. Not reachable: Zenodo, the Palomar registry, the
source paper of Arhangel'skii; GitHub issue search was mostly rate-limited. The survey of Arhangel'skii and van Mill
(2014) was seen only through search extracts.
