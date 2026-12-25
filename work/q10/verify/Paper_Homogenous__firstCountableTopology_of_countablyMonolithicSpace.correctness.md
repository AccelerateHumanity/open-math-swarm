# Correctness check: Homogeneous.firstCountableTopology_of_countablyMonolithicSpace

Verdict: not refuted. The claim is partial only; Problem 15 stays unresolved. All steps rechecked by hand;
no Lean check, and no computation (the objects are infinite, there is no finite data).

* A holds. F (countable intersection of closed G_delta sets) is a closed G_delta; if inside the compact metrizable
  K_a it has a relative G_delta point, which is G_delta in X. Countable tightness gives cl{x_a} = union of the K_a,
  and compactness gives the contradiction. For compact Hausdorff X, G_delta point = point of countable character.
* B holds. Arhangel'skii's bound for 15 => 16; Cech-Pospisil (all characters >= omega_1 gives >= 2^{omega_1} points)
  plus homogeneity for the converse when c < 2^{omega_1}.
* C holds. (2) => (1): indices recomputed, Z = P x Z, P = X_0 x Z = P x P sends y to (x,y); the swap map sends x to y;
  countable products of omega-monolithic compacta are omega-monolithic. (1) => (2): Z = Y^omega absorbs itself.
  The version for Problem 16 also holds.
* D holds, and matches the Lean source read (`Rules`, `Valid`, `bip`, `Block`, `next_absorbs`). There the default
  point is one p per graph (indexed copies of the same p). If p is not G_delta, the set of clopen tests missing p is
  uncountable, so there are uncountably many root vertices and D applies to every such block. Resetting all other
  vertices to p satisfies the mask clauses too (`good`: p is in no test).
* E holds. Y has at most w(Y) clopen sets; F_a is an intersection of at most |a| clopen sets; since k >= m >= 2^omega,
  |a|·omega + omega < k in all cases, including finite a. The CH example and the omega_2 remark follow.
* The Lean statement matches what is discussed (empty space harmless; Type-level spaces suffice for all constructions).
* Open Math Agents: PR 94405 is the separable/non-separable reduction of Problem 15; the separable case is proved
  there and the non-separable case is marked open. Confirmed in the clone and in the fetched PR head.

Minor, not flaws of the stated claim:
* The write-up says only case splits are posted for 16. The clone also has a reduction (R1.H2.R1, @ordinarybob)
  that proves card <= c for sequential spaces with a dense set of size <= c.
* A follows quickly from the standard fact that an omega-monolithic compactum of countable tightness has a G_delta
  point (Arhangel'skii; recalled, no source opened), so it should be presented as known or folklore.

Not opened: Arhangel'skii 2013, the Arhangel'skii-van Mill survey, Zenodo, Palomar; the GitHub API refused PR bodies
and issue search was rate-limited. Web searches (extracts only) showed no resolution of Problem 15.
