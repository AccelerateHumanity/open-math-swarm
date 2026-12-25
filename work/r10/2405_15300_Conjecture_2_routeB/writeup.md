# arXiv:2405.15300, Conjecture 2 (route B): already solved; partly formalised independent argument

**Statement** (Anagnostopoulou-Merkouri, Burness, arXiv:2405.15300v2, p. 5): R_sol(S_n) = R_sol(A_n) = 2 for all
sufficiently large n. R_sol(G) is the least positive k such that every k-tuple of core-free soluble subgroups of G is
regular. For k = 2 regular means H ∩ K^x = 1 for some x in G.

**Verdict: already solved (affirmatively), according to the Kourovka Notebook.** Problem 21.3(a), posed by the same
authors, is this statement. arXiv:1401.0300v51 marks it "Yes, we can (A. Rizzoli, Preprint, 2026,
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka_21_3a.pdf)". Routes A and C found the
entry; it was re-read here. The preprint could not be opened, so its proof was not checked or compared.
Part (b) (does n >= 21 suffice?) is not marked as answered, and nothing below addresses it.

The argument below was found before the notebook entry was known here. No priority is claimed. Its relation to
Rizzoli's proof is unknown. Lemma 1 is formalised (`good_all` in `draft.lean`, compiles, no `sorry`).
Lemmas 2 and 3 and the conclusion exist **only on paper** and have had no second check; no numerical tests were run.

## Lemma 1 (counting; formalised)

For g in Sym(n) let s(g) be the number of moved points. For every soluble H <= Sym(n) and every real z >= 0:

1. |H| <= 64^n, and sum_{g in H} z^{s(g)} <= exp(30000 n z^2).
2. There is an equivalence relation R on the points, with classes of size at most 4, such that the sum of z^{s(g)}
   over the g in H that do not preserve every R-class is at most C n z^3 exp(C n z^2), with C = 2000000.

*Proof.* Induction on n. If z >= 1/64 everything follows from |H| <= 64^n. If H is intransitive, H embeds in a product
of two smaller groups and the bounds multiply. If H is transitive and nontrivial, take a nontrivial abelian normal
subgroup N. Its orbits are r blocks of equal size m >= 2, n = rm. N acts regularly on each block, which gives:
- an element of H that fixes a block and is not the identity on it fixes at most m/2 of its points;
- a block has a set of at most log2(m) + 2 points such that elements of H agreeing there agree on the block. So the
  number of maps from one block to another induced by H is at most m^(log2(m)+2) <= 8^m (integer part of log2).

Let P be the group induced on the blocks. For z <= 1/64, summing block by block,
sum_H z^s <= (1 + (64z)^e)^r * sum_{t in P} ((8z)^m)^{s(t)}, with e = 2, or e = 3 if m >= 5. Induction applied to P gives
(1). For (2), if m <= 4 let R be "same block": only elements acting nontrivially on the blocks count, and (8z)^{2m} <=
64 z^3. If m >= 5 let R be equality and use e = 3.

## Lemma 2 (union bound; paper only)

Let H, K be soluble with relations R, S. For uniform x in S_n, the probability that some g != 1 in H has
x g x^-1 in K, where g does not preserve all R-classes or x g x^-1 does not preserve all S-classes, is O(n^{-1/2}).

*Proof.* Take z = sqrt(s/n) in Lemma 1. K has at most (A n/s)^{s/2} elements moving s points; H has at most
C s^{3/2} n^{-1/2} (A n/s)^{s/2} such elements not preserving R. The centraliser of g in S_n has order
(n-s)! prod_i i^{c_i} c_i! <= (n-s)! s^{s/2}, where c_i is the number of i-cycles, i >= 2. Also n^s (n-s)! <= e^s n!.
So the expected number of pairs is at most n^{-1/2} sum_s C s^{3/2} (B/sqrt(s))^s = O(n^{-1/2}). The other case is
symmetric (replace x by its inverse).

## Lemma 3 (common pairs; paper only)

Let J(x) be the set of ordered pairs a != b with a R b and x(a) S x(b). There is an absolute d > 0 with
P(J(x) empty) >= d for n >= 72.

*Proof.* There are at most 3n ordered pairs a R b, a != b, and each is in J(x) with probability at most 3/(n-1). So
E|J| <= 18 and P(|J| <= 36) >= 1/2. Let U_j = {x : |J(x)| <= j}. If |J(x)| = j >= 1, choose (a,b) in J(x) and
replace x by x' = x∘(b w). For all but at most 36 points w no new pair appears and (a,b) disappears, so x' lies in U_{j-1}.
Given x', there are n choices for b, then at most 4 for a, then at most 4 for w (x'(w) S x'(a)). Hence
|U_j \ U_{j-1}| (n-36) <= 16 n |U_{j-1}|, so |U_j| <= 33 |U_{j-1}| when n >= 72, and P(U_0) >= 33^{-36}/2.

## Conclusion (paper only)

If J(x) is empty and the event of Lemma 2 fails, then H and x^-1 K x meet trivially: a common g != 1 would preserve all
R-classes, x g x^-1 would preserve all S-classes, and any a with g(a) != a would give (a, g(a)) in J(x).
For A_n we need x even. The set U_0 is invariant under x -> t∘x for a transposition t swapping two S-equivalent points;
if S is equality, U_0 is everything. So at least half of U_0 is even, and d/2 > O(n^{-1/2}) for large n.
Finally R_sol > 1, because S_n and A_n have nontrivial core-free soluble subgroups for large n.

The constants are very poor, so this gives no useful n_0.

## Lean

`draft.lean` contains Lemma 1 (`good_all`) and the definition `Statement` of the conjecture. It does **not** contain a
theorem `solution`. Missing: Lemmas 2 and 3 and the conclusion. It was not submitted to the checker.

## Sources

- arXiv:2405.15300v2 and arXiv:1401.0300v51, Problem 21.3: relevant passages read in full text.
- Not opened: Rizzoli's preprint, Zenodo, Palomar registry, Semantic Scholar. Several GitHub searches were rate-limited.
