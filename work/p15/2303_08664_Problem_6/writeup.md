# Problem 6 of "Grzegorczyk and Whitehead points: the story continues"

Source: R. Gruszczynski, S. Jockwich Martinez, arXiv:2303.08664v2, Section 6, Problem 6.

## Statement

"In Theorem 6.2 we have shown that the generalized interpolation axiom is consistent with the standard axioms for
BCAs. However, what we do not know is whether there are contact algebras in which both the axioms (GIA), (C6) hold,
and there is at least one W-representative. Thus we ask: are there such BCAs?"

Definitions are those of the paper. Contact axioms (C0)-(C4); x ≪ y iff not x C −y; (C6): x C −x for x ∉ {0,1}.
(GIA): for every x and every Y ⊆ B, if x ≪ y for all y ∈ Y, then some z has x ≪ z and z ≪ y for all y ∈ Y.
An abstractive set A satisfies (r0) 0 ∉ A, (r1) different members are ≪-comparable, and (A) no non-zero x is below
all members. A covers D if every a ∈ A has some d ∈ D with d ≤ a. A W-representative is an abstractive set A such
that every abstractive set covered by A covers A.

Conventions. The paper prints (A) without "non-zero". Read literally, 0 is below everything, so no set is abstractive
and the answer is trivially no; "non-zero" is clearly meant and is used here. The one-element algebra (0 = 1) is
excluded, because there the empty set would vacuously be abstractive; the paper says that abstractive sets are infinite.

## Verdict

**No such algebra exists.** Under (GIA) and (C6) there is not even an abstractive set.

## Proof

**Lemma.** In a BCA with (GIA) and (C6), x ≪ y implies x = 0 or y = 1.

Recall that x ≪ y implies x ≤ y: otherwise x·(−y) ≠ 0 is in contact with itself, hence x C −y.
Let x ≪ y and Y = {w : x ≪ w}. By (GIA) there is z with x ≪ z and z ≪ w for all w ∈ Y. The first property says
z ∈ Y, so the second gives z ≪ z, that is, not z C −z. By (C6), z ∈ {0,1}. If z = 0, then x ≤ z gives x = 0.
If z = 1, then y ∈ Y gives 1 ≪ y, so y = 1. ∎

**Theorem.** A BCA with 0 ≠ 1, (GIA) and (C6) has no abstractive set, hence no W-representative.

Let A be abstractive. A is non-empty, since otherwise 1 would be a non-zero lower bound. A ≠ {1} for the same reason,
so some b ∈ A has b ≠ 1. Let y ∈ A be different from b. By (r1), b ≪ y or y ≪ b. The second is impossible by the
Lemma, since y ≠ 0 and b ≠ 1. So b ≪ y and b ≤ y. Thus b is a non-zero lower bound of A, against (A). ∎

## Consequences and sharpness

1. **Classification.** (C0)-(C4), (GIA) and (C6) together hold exactly when x C y ⟺ x ≠ 0 and y ≠ 0, the largest
   contact relation. If x, y ≠ 0 were not in contact, then x ≪ −y, against the Lemma. The converse is a direct check.
2. **Theorem 6.3 of the paper** (BCA + (GIA) + (C6) gives Q_W ⊆ Q_G) is true, but vacuous: Q_W is empty.
3. **(C6) cannot be dropped.** Let B be the finite and cofinite subsets of ω, with overlap as contact. Here ≪ is ≤,
   so (GIA) holds with z = x. Let T = {t_n}, t_n = {k : k ≥ n}. T is abstractive. If T covers an abstractive D, no
   member d of D is finite: otherwise some t_n is disjoint from d, some e ∈ D has e ≤ t_n, and e and d are disjoint,
   non-zero and comparable. So each d ∈ D is cofinite and contains some t_n, that is, D covers T. Hence T is a
   W-representative.
4. **By-product: Problem 1 of the paper.** It asks for an incomplete BCA with overlap as contact and a
   W-representative. The algebra in 3 is one. It is incomplete, since the singletons {2k} have no supremum: a cofinite
   upper bound can always lose one odd number.
5. **By-product: Corollary 3.1 of the paper** says that atomic algebras have no abstractive sets. With "non-zero" in
   (A) this is false: T is abstractive in the atomic algebra of 3, and also in P(ω) with overlap. Under the literal
   (A) it is true, but then no algebra has abstractive sets.

## Lean verification

`solution.lean` was accepted by the project's checker: id `own_arXiv_2303_08664_Problem_6_1ed1d6e7`, axioms propext,
Classical.choice and Quot.sound only. The checked target is `solution : ¬ Statement`, in every universe. The same file
also proves:

* `wb_trivial` (the Lemma) and `gia_coherence_iff` (item 1);
* `no_nonempty_abstractive`, which needs no assumption 0 ≠ 1, and `no_abstractive`;
* `gia_with_wrep` (item 3, with contact equal to overlap).

Only on paper: the incompleteness in item 4, and items 2 and 5.

## Limits of the prior-art search

The project's lookup found no tracker, GitHub issue or repository that names the arXiv number. The GitHub searches by
content were rate limited, and Zenodo, Semantic Scholar and the Palomar registry could not be opened. Three web
searches (extracts only) found no later paper that settles the problem. The argument is very short, so an earlier
observation of it elsewhere cannot be excluded. The journal version was not compared with arXiv v2.

## References

* R. Gruszczynski, S. Jockwich Martinez, Grzegorczyk and Whitehead points: the story continues, arXiv:2303.08664v2;
  J. Philos. Logic (2024) (journal data from a search extract).
