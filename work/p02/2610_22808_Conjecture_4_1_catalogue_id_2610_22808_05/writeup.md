# Conjecture 4.1 of arXiv:2610.22808 is false

**Source.** G.C. Lau, W.C. Shiu, *Complete characterization of disconnected one-point unions of cycles with
local antimagic chromatic number 2*, arXiv:2610.22808v2 (23 Oct 2026), Conjecture 4.1, p. 24:

> For connected graphs G of order n ≥ 3 without pendant vertices, there exist graphs mG such that
> χ_la(mG) = mn − k for each m ≥ 2 and 0 ≤ k ≤ mn − 2. Moreover, characterize all such graphs G.

A labelling is a bijection f: E → {1,…,q}; f⁺(x) is the sum of the labels at x; f is local antimagic if
f⁺(x) ≠ f⁺(y) for every edge xy; χ_la is the least number of distinct sums over all local antimagic labellings;
mG is the disjoint union of m copies of G. The paper notes that the cases m = 2, 3 with k = mn − 2 hold.

**Verdict.** The existence assertion is false, also on the weakest reading, where n and G may depend on m and k.
The second sentence is a request, not an assertion.

* *Reading with n prescribed.* Fails at once for n = 3: the only graph is K₃, and the single number χ_la(mK₃)
  cannot equal 3m − k for every k in 0..3m−2.
* *Weakest reading* (for each m ≥ 2 and k ≥ 0 some n ≥ 3 with k ≤ mn − 2 and some G of order n). Refuted by:

**Theorem.** Let s ≥ 1 and m ≥ 20s. Every graph G of order n ≥ 3 with all degrees ≥ 2 has χ_la(mG) ≤ mn − s.

Hence, for every fixed k and every m ≥ 20(k+1), *no* connected G without pendant vertices has χ_la(mG) = mn − k.
In particular k = 0 fails for all m ≥ 20, and excluding k = 0 (or finitely many k) does not repair the statement.

The Lean file proves the case m = 100, k = 0, which refutes the weakest reading, and derives that the
reading with n prescribed fails too. The theorem for general s and m ≥ 20s is proved below by hand only.

## Proof

Let q = |E(G)|; q ≥ n ≥ 3. Fix a vertex v of G, of degree d ≥ 2. Copies 1,…,2s of G are called *special*.

**Step 1 (forced coincidences).** For i = 1..s, consider the copies v' and v'' of v in the special copies 2i−1 and 2i.
With offset c = (i−1)(3d−2), give the d edges at v' the labels c+1, c+3, …, c+2d−3, c+3d−2 and the d edges at v''
the labels c+2, c+4, …, c+2d−2, c+2d−1. These 2d labels are distinct (3d−2 > 2d−1 as d ≥ 2) and lie in
[c+1, c+3d−2]. The two sums agree: the first d−1 labels at v'' exceed those at v' by d−1 in total, and the last label
at v' exceeds the last one at v'' by d−1. All labels used are at most s(3d−2) ≤ 3sq ≤ mq.
Assign the remaining labels to the remaining edges of mG by a uniformly random bijection. Whatever happens, the sums at the
s disjoint pairs (v', v'') agree, so at most mn − s different sums occur. It remains to show that with positive
probability no edge of mG is a *tie* (equal sums at its ends). (No label is prescribed outside the special copies.)

**Step 2 (counting lemma).** Let S be a set of t integers and κ an integer. The number of pairs (a,b) ∈ S² with
a + b − κ ∈ S is at most (3t²+1)/4.
*Proof.* Let s₁ < … < s_t be S, and let W be the set of index pairs (i,j) of solutions, with h = ⌊t/2⌋. For l = 1..h the index pairs with
min(i, t+1−j) = l form a hook, the row i = l (j ≤ t+1−l) followed by the column j = t+1−l (i ≥ l), along which
a + b is strictly increasing. So the values a+b−κ ∈ S are distinct along a hook, and it has at most t points of W.
All other pairs have i > h and j ≤ t−h: at most (t−h)² of them. The total ht + (t−h)² is 3t²/4 for even t and (3t²+1)/4 for odd t. ∎

**Step 3 (two adjacent vertices of degree 2 never tie).** If N(x) = {y,z}, N(y) = {x,w}, the common edge cancels and a tie
means that the different edges xz, yw have the same label.

**Step 4 (edges in the special copies).** Let xy be an edge of a special copy. Either a tie is impossible, or there is an edge e with
exactly one end in {x,y} and not incident with v:
if x = v, take e = yz with z ≠ v (d(y) ≥ 2), and similarly if y = v. If x,y ≠ v and no such e exists, then
all neighbours of x other than y, and of y other than x, equal v; both degrees are 2 and Step 3 excludes a tie.
Condition on the labels of all edges of the special copies except e. The label of e is then uniform on a set of
(m−2s)q + 1 labels and at most one value gives a tie. So P(tie) ≤ 1/((m−2s)q+1).
There are 2sq such edges, and the expected number of ties there is less than 2s/(m−2s) ≤ 1/9.

**Step 5 (other edges).** Let xy be an edge of a non-special copy. If both degrees are 2, there is no tie. Otherwise, up to exchanging x and y,
there are edges e₁, e₂ ≠ xy at x and e₃ ≠ xy at y; they are three different edges. Condition on the labels of all edges of the special copies and of
this copy, except e₁, e₂, e₃. The labels (a,b,c) of e₁,e₂,e₃ are then uniform among the t(t−1)(t−2) ordered triples of distinct
elements of a set S of t = (m−2s−1)q + 3 labels, and a tie means a + b − c = κ with κ fixed. Since c is determined by (a,b), Step 2 gives
P(tie) ≤ (3t²+1)/(4t(t−1)(t−2)).
There are (m−2s)q such edges. As m−2s ≥ 18 and q ≥ 3, we have t ≥ 54 and (m−2s)q/t < (m−2s)/(m−2s−1) ≤ 18/17. Also
(3t²+1)/(4(t−1)(t−2)) decreases in t and is 8749/11024 < 0.794 at t = 54. The expected number of ties there is below 0.794·18/17 < 0.841.

**Step 6.** The expected total number of ties is below 0.112 + 0.841 < 1. So some labelling has no tie: it is local antimagic with at most mn − s
different sums. ∎

Only "all degrees ≥ 2" was used; it follows from "connected, order ≥ 3, no pendant vertex".

## Verification

* `solution.lean`: accepted by the project's Lean checker in disproof mode (`theorem solution : ¬ Statement`; axioms propext, Classical.choice, Quot.sound).
  There `Statement` is the weakest reading, `StatementEveryOrder` the reading with n prescribed, and `not_everyOrder` refutes the latter.
  The formal argument is the one above with m = 100, s = 1, with permutations counted instead of probabilities.
* `check.py`: tests the lemma of Step 2 on 3000 random cases and samples the random labelling for m = 20, s = 1 on K₃, K₄, K₄−e, K₆, K₂,₅, a wheel and
  the Petersen graph. In each case about half or more of the samples were local antimagic with a repeated sum, and the mean number of ties was below 0.7.

## What is not settled

* The values 2 ≤ m < 20 with k = 0 are not covered by the proof; they are not needed for the refutation.
* For which (m, k, n) a graph exists, and the requested characterization, remain open. The constant 20 is not optimized.
* The method, a random labelling with a first-moment bound, is in the spirit of Haslegrave's existence theorem, which was seen only in a search extract. His theorem is not used.

## Prior art

Web searches (content, paper title, Haslegrave's theorem and copies of graphs) showed no resolution. The project's tracker lookup had no mention of the paper.
GitHub was searched only in part because of rate limits: no repository names the paper, and the six issues or pull requests found for
"local antimagic" concern, by their titles, other conjectures (total labellings, the leaf conjecture, regular disconnected graphs); they were not opened, and the search of issues for the paper's number got no answer. Zenodo, the Palomar registry and Semantic Scholar could not be reached. These were NOT searched.

## References

1. G.C. Lau, W.C. Shiu, arXiv:2610.22808 (read: definitions, introduction, Section 4).
2. J. Haslegrave, Proof of a local antimagic conjecture, DMTCS 20(1) (2018) #18, arXiv:1705.09957 (extract only).
3. M. Bača, A. Semaničová-Feňovčíková, Wang, Local antimagic chromatic number for copies of graphs, Mathematics 9 (2021) 1230 (extract only).
