# Problem 2 of "Grzegorczyk and Whitehead points: the story continues"

Source: R. Gruszczynski, S. Jockwich Martinez, arXiv:2303.08664v2, Section 5, Problem 2.

## Statement (verbatim)

"Show that 'Q^ω_W ⊆ Q_G' cannot be deduced from the axioms for Boolean contact algebras extended with the
interpolation axiom. That is, find an algebra B ∈ BCA + (IA) + (∄At) that has a W-representative which is not a
G-representative. Similarly, show that 'Q^ω_W ⊆ Q_G' is not true in some B ∈ BCA + (C6) + (∄At)."

Definitions are those of the paper: contact axioms (C0)-(C4); x ≪ y iff not x C −y; (IA): x ≪ y gives z with
x ≪ z ≪ y; (C6): x C −x for x ∉ {0,1}. An abstractive set A satisfies (r0) 0 ∉ A, (r1) different members are
≪-comparable, and (A) no x is below all members (the paper prints this without "non-zero", which is clearly
meant, since 0 is below everything). A covers D if every a ∈ A has some d ∈ D with d ≤ a. A W-representative is
an abstractive set A such that every abstractive set covered by A covers A. A G-representative is a non-empty Q
with (r0), (r1), (r2) every u ∈ Q has v ∈ Q with v ≪ u, (r3) if x and y both overlap every member of Q then
x C y. Q^ω_W: the W-representatives of coinitiality ω.

## Results

1. **The first half is false.** BCA + (IA) alone proves Q^ω_W ⊆ Q_G. Coherence is superfluous in Theorem 5.3 of
   the paper, and atomlessness is not needed either.
2. **The second half is true.** An explicit atomless algebra in BCA + (C6) has a W-representative of coinitiality
   ω that is not a G-representative.
3. **Uncountable reading.** The sentence "That is, find an algebra ..." does not repeat the superscript ω. Read
   literally, without the countability restriction, it asks for something that exists: there is an atomless
   algebra in BCA + (IA), and even one in BCA + (IA) + (C6), with a W-representative that is not a
   G-representative. By 1 its coinitiality is necessarily uncountable. So (GIA) in Theorem 6.3 of the paper
   cannot be weakened to (IA).

Verdict: Problem 2 as posed (both halves, about Q^ω_W) is refuted, because its first half is.

Two facts are used throughout. x ≪ y implies x ≤ y. Every abstractive set A satisfies (r2): for u ∈ A, u is not
below all members, so some v ∈ A has u ≰ v, and then (r1) leaves only v ≪ u.

## 1. (IA) suffices

Let A be a W-representative with a coinitial decreasing sequence. By (r2), pass to a coinitial sequence (x_i) with
x_{i+1} ≪ x_i. Conditions (r0), (r1), (r2) hold for A, so suppose (r3) fails: u and v overlap every x_i, and
u ≪ −v. By (IA) and dependent choice take u_0 = −v and u ≪ u_{i+1} ≪ u_i. Put d_i = u_i·x_i.

* d_i ≥ u·x_i ≠ 0.
* d_{i+1} ≪ d_i, since x ≪ u and y ≪ w give x·y ≪ u·w in every BCA.
* If z ≤ d_i for all i, then z ≤ x_i for all i, so z is below all members of A and z = 0.

So {d_i} is abstractive, and A covers it because d_i ≤ x_i. Since A is a W-representative, some a ∈ A satisfies
a ≤ d_0 ≤ −v, against a·v ≠ 0. ∎

The paper derives (A) for (d_i) from (C6), and remarks that there is "no way to escape the coherence axiom in the
construction". The third item above is the missing observation: (A) is inherited from A.

## 2. A coherent atomless algebra where the inclusion fails

Let K be an atomless Boolean algebra (for instance the clopen subsets of the Cantor space). Let the grid be
ω × {0,1,2}, and call cells adjacent if both coordinates differ by at most 1 (so a cell is adjacent to itself).
Let G be the algebra of functions x from the grid to K that on each of the three columns are eventually 0 or
eventually 1. Put x C y iff some cell of supp x is adjacent to some cell of supp y. Then x ≪ y iff y = 1 on every
cell adjacent to a cell of supp x.

* (C0)-(C4) are immediate, since supp(y+z) = supp y ∪ supp z.
* Atomless: if x(p) ≠ 0, take 0 < b < x(p) and the function equal to b at p and 0 elsewhere.
* (C6): suppose x ≠ 0 and x ≪ x. Then x(p) ≠ 0 implies x = 1 at all cells adjacent to p, including p. The grid is
  connected, so x = 1.

Let t_n be 1 on rows ≥ n and 0 elsewhere, and T = {t_n}.

* T is abstractive: t_{n+1} ≪ t_n, and every cell lies outside some t_n.
* T has coinitiality ω: it has no least element, so no finite sequence is coinitial.
* T is not a G-representative: the indicators of columns 0 and 2 overlap every t_n, but no cell of column 0 is
  adjacent to a cell of column 2.
* T is a W-representative. Let D be an abstractive set covered by T. Members of D are pairwise ≤-comparable. For
  b ∈ D let S(b) be the set of columns on which b is eventually 1; S is monotone.
  * S(b) ≠ ∅. Otherwise supp b lies in rows < n for some n. Some d ∈ D has d ≤ t_n, so b·d = 0. But b and d are
    comparable and non-zero, a contradiction.
  * Choose b ∈ D with |S(b)| least. Then S(b) ⊆ S(c) for all c ∈ D.
  * Take c ∈ D with c ≪ b. If i ∈ S(b), then i ∈ S(c), so b is eventually 1 on column i and on the columns next to
    it. Hence S(b) is closed under neighbours and non-empty, so S(b) = {0,1,2}.
  * Therefore S(d) = {0,1,2} for every d ∈ D, that is, t_n ≤ d for some n. So D covers T. ∎

By part 1, (IA) must fail in G.

## 3. Uncountable coinitiality

Let L be a compact linearly ordered space with top element ⊤, such that countably many points below ⊤ always have
an upper bound below ⊤, and ⊤ has no immediate predecessor. Examples are L = [0, ω_1] and the closed long ray. Let
X = L × [0,1], a compact Hausdorff space, and P = {(a,t) ∈ X : a < ⊤}, which is dense in X. Let F be the algebra
of all functions P → K, and put x C y iff the closures in X of supp x and supp y meet.

* (C0)-(C4) are clear, and F is atomless as in part 2.
* (IA): if x ≪ y, normality of X gives an open U containing cl supp x whose closure misses cl supp(−y). The
  indicator of U ∩ P is the required z.
* (C6) holds if L is connected, for instance for the closed long ray: cl supp x ∪ cl supp(−x) = X by density, and
  X is connected.

Let t_a be the indicator of {(b,s) ∈ P : b > a}, and T = {t_a : a < ⊤}. T is abstractive. It is not a
G-representative: the indicators of {s ≤ 1/3} and {s ≥ 2/3} overlap every t_a, but their supports have disjoint
closures.

**T is a W-representative.** Let D be abstractive and covered by T.

(a) *Countable subsets of D have a lower bound in D.* Given b_n ∈ D, choose (a_n, s_n) in supp b_n and a < ⊤ with
all a_n ≤ a. Take c ∈ D with c ≤ t_a. If b_n ≤ c, then b_n(a_n, s_n) ≤ t_a(a_n, s_n) = 0, a contradiction. So
c ≤ b_n for all n.

(b) *Tube lemma.* If the closure of S ⊆ X misses {⊤} × [0,1], then its projection to L is compact and misses ⊤, so
there is a < ⊤ with p_1 ≤ a for all p ∈ S.

(c) For b ∈ D let E(b) = {s : (⊤,s) ∈ cl supp b} and N(b) = {s : (⊤,s) ∈ cl supp(−b)}. Both are closed, and
E(b) ∪ N(b) = [0,1] by density of P. If c ≪ b then E(c) ∩ N(b) = ∅.

Since [0,1] is second countable, the intersection of all E(b), b ∈ D, equals the intersection of countably many of
them. By (a) there is c ∈ D with E(c) ⊆ E(b) for all b ∈ D. For any b ∈ D take d ∈ D with d ≪ b; then
E(c) ⊆ E(d), so E(c) ∩ N(b) = ∅. With b = c this gives E(c) = [0,1] \ N(c), so E(c) is clopen, hence empty or
all of [0,1].

* E(c) = ∅: by (b), supp c lies in {p_1 ≤ a} for some a < ⊤. Some d ∈ D has d ≤ t_a, so c·d = 0, impossible for
  comparable non-zero elements.
* E(c) = [0,1]: then N(b) = ∅ for every b ∈ D. By (b) applied to supp(−b), there is a < ⊤ with t_a ≤ b. So D
  covers T. ∎

## Lean verification

`solution.lean` was accepted by the project's checker: id `own_arXiv_2303_08664_Problem_2_5d1d8c89`, axioms propext,
Classical.choice and Quot.sound only. It contains:

* `omegaInclusion_of_interpolation` and `not_firstHalf`: part 1, for algebras in every universe.
* `secondHalf`: part 2.
* `uncountable_example`: part 3 with (IA), for L = [0, ω_1].
* `coherence_CF`: (C6) for the algebra of part 3 when L is connected. The closed long ray itself was not
  constructed in Lean, so the version of part 3 with (IA) and (C6) together rests on the written argument.
* `solution : ¬ Statement`, where `Statement` is the conjunction of the two halves of Problem 2. It follows from
  part 1 alone; the other results are separate theorems in the file.

## Limits of the prior-art search

Web searches (extracts only) and the project's lookup found no later paper settling the problem. Zenodo, Semantic
Scholar and the Palomar registry could not be opened, and GitHub searches were rate limited, so a prior solution
there cannot be excluded.

## Correction (December 25, 2026): partly known before

The first half is Theorem 5.3 of L. Biacino, G. Gerla, 'Connection structures: Grzegorczyk's and Whitehead's definitions of point', Notre Dame J. Formal Logic 37 (1996), 431-439, https://doi.org/10.1305/ndjfl/1039886519. We found no earlier source for the second half.

Only the remaining part is without an earlier source that we could find.

## References

* R. Gruszczynski, S. Jockwich Martinez, Grzegorczyk and Whitehead points: the story continues, arXiv:2303.08664;
  J. Philos. Logic 53 (2024) 695-719 (journal data from a search extract).
* L. Biacino, G. Gerla, Connection structures: Grzegorczyk's and Whitehead's definitions of point, Notre Dame J.
  Formal Logic 37 (1996) 431-439 (cited through the paper above, not read).
