# No family is "totally MAD" under the definition as printed and formalized

**Flaw in a formal statement.** The formal statement does not say what its source means. The Lean proof shows the flaw; the real problem is not settled by it.

Statement: `OpenProblemsInTopologyII.Chapter19.problem_410` in [`FormalConjectures/Books/OpenProblemsInTopologyII/Chapter19.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter19.lean) (tagged `research open` at commit `5f2098d`). It is disproved here in Lean.

## What was shown

Problem 8 (number 410) in Hrušák and Simon, *Completely separable MAD families* (*Open Problems in Topology II*, 2007, p. 182), asks whether a totally MAD family, a notion due to Dow, exists in ZFC. The Lean statement copies the printed definition: a MAD family $\mathcal A$ is totally MAD if, for every infinite $\mathcal B\subseteq\mathcal A$, no $\mathcal D\subseteq\mathcal A$ with $|\mathcal D|<\mathfrak c$ is totally bounded with respect to $\mathcal B$. What was proved is that no family satisfies this definition, because nothing forbids $\mathcal D=\mathcal B$, and a countably infinite $\mathcal B$ is always totally bounded with respect to itself. This does not answer Problem 8: the same page credits Dow with proving existence under $\mathfrak b=\mathfrak c$, which the literal definition contradicts, and in his manuscript Dow states the definition with the same omission but verifies the property only when $\mathcal B$ and the small family are disjoint. If one requires $\mathcal D\subseteq\mathcal A\setminus\mathcal B$, every MAD family is totally MAD under $\mathfrak b=\mathfrak c$ (short argument below, not part of the Lean proof), so the intended statement cannot be refuted in ZFC if ZFC is consistent; no resolution of it was found in our search. The gap is therefore in the printed definition, which the formalizers transcribed faithfully. The observation is not new: the repository topology-by-example recorded the same defect, with the same argument, in its own Lean version of Problem 8 in a scan dated 8 December 2026 and corrected its definition on 9 December, and the repository goldbach-proofs (Open Conjecture Platform) published a Lean refutation of this same Formal Conjectures statement on 16 December 2026. The companion statement `problem_410_bounding` uses the same definition and needs the same correction.

## Suggested correction of the formal statement

Require the small family to be disjoint from `ℬ`:

```lean
/-- No subfamily of size less than `𝔠` that is disjoint from an infinite `ℬ ⊆ 𝒜` is totally
bounded with respect to `ℬ`. The printed definition omits the disjointness. Without it, a
countably infinite `ℬ` is totally bounded with respect to itself and no family qualifies. -/
def IsTotallyMAD (𝒜 : Set (Set ℕ)) : Prop :=
  IsMAD 𝒜 ∧ ∀ ℬ ⊆ 𝒜, ℬ.Infinite → ∀ 𝒟 ⊆ 𝒜 \ ℬ, #𝒟 < 𝔠 → ¬ IsTotallyBoundedWrt 𝒟 ℬ
```

The only change is `𝒟 ⊆ 𝒜 \ ℬ` in place of `𝒟 ⊆ 𝒜`. We have not compiled it against the upstream file. It repairs both `problem_410` and `problem_410_bounding`, whose own text stays the same. As it stands, the conclusion of `problem_410_bounding` is always false, so that statement is equivalent to $\mathfrak b\neq\aleph_1$.

The condition matches the way Dow verifies the property in Proposition 2.6 of his manuscript. The repository topology-by-example made the same change to its own version on 9 December 2026, and it records a Lean proof that the corrected statement holds under CH (we read that proof but did not compile it).

The module header could also cite A. Dow, "On MAD families and sequential order" (1996), whose manuscript contains both the notion and the question. The chapter cites a different paper of Dow for the notion.

## The argument in words

**Definitions** (as in the Lean file, which follows p. 182 of the chapter). All sets are subsets of $\mathbb N$, $[0,n)=\{0,\dots,n-1\}$, and $\mathfrak c=2^{\aleph_0}$.

- A family $\mathcal A$ is *MAD* if it is infinite, all its members are infinite, distinct members have finite intersection, and every infinite $X\subseteq\mathbb N$ has infinite intersection with some member of $\mathcal A$.
- Let $\mathcal D$ and $\mathcal B$ be infinite families. $\mathcal D$ is *totally bounded with respect to* $\mathcal B$ if for every infinite $\mathcal B'\subseteq\mathcal B$ and every $h:\mathcal B'\to\mathbb N$ there is $A\in\mathcal D$ such that $A\cap\bigcup_{B\in\mathcal B'}(B\setminus[0,h(B)))$ is infinite.
- $\mathcal A$ is *totally MAD* if it is MAD and, for every infinite $\mathcal B\subseteq\mathcal A$, no $\mathcal D\subseteq\mathcal A$ with $|\mathcal D|<\mathfrak c$ is totally bounded with respect to $\mathcal B$.

**Theorem.** With these definitions, no family is totally MAD.

**Proof.** Suppose $\mathcal A$ is totally MAD.

1. Since $\mathcal A$ is infinite, it has a countably infinite subfamily $\mathcal B$. By Cantor's theorem, $|\mathcal B|=\aleph_0<\mathfrak c$.
2. Apply the definition with $\mathcal D=\mathcal B$. This is allowed, because $\mathcal B$ is an infinite subfamily of $\mathcal A$ and also a subfamily of size less than $\mathfrak c$. So $\mathcal B$ is not totally bounded with respect to itself.
3. But it is. Let $\mathcal B'\subseteq\mathcal B$ be infinite and let $h:\mathcal B'\to\mathbb N$ be arbitrary. Pick any $B_0\in\mathcal B'$; then $B_0\in\mathcal B$. The set $B_0\setminus[0,h(B_0))$ is contained in $B_0\cap\bigcup_{B\in\mathcal B'}(B\setminus[0,h(B)))$. It is infinite, because $B_0$ is a member of $\mathcal A$, hence infinite, and only finitely many points were removed. So $A=B_0$ is the required witness.
4. Steps 2 and 3 contradict each other. ∎

**What is used.** Only that $\mathcal A$ is infinite and has infinite members. Almost disjointness and maximality play no role, so the theorem concerns the wording of the definition and says nothing about MAD families as such.

**Why the intended question is untouched** (a remark, not part of the Lean proof). Require in addition that $\mathcal D$ be disjoint from $\mathcal B$, that is, $\mathcal D\subseteq\mathcal A\setminus\mathcal B$. Step 2 is then no longer available. Moreover, if $\mathfrak b=\mathfrak c$, then every MAD family $\mathcal A$ has the corrected property:

- Let $\mathcal B\subseteq\mathcal A$ be infinite and let $\mathcal D\subseteq\mathcal A\setminus\mathcal B$ have size less than $\mathfrak c$. Choose distinct $B_0,B_1,\dots$ in $\mathcal B$.
- For $A\in\mathcal D$ every $A\cap B_n$ is finite, since $A\neq B_n$. Let $f_A(n)$ be the least $m$ with $A\cap B_n\subseteq[0,m)$.
- Since $|\mathcal D|<\mathfrak b$, there is $g:\mathbb N\to\mathbb N$ such that, for every $A\in\mathcal D$, $f_A(n)\le g(n)$ for all but finitely many $n$.
- Put $\mathcal B'=\{B_n:n\in\mathbb N\}$ and $h(B_n)=g(n)$. Each $A\in\mathcal D$ meets $B_n\setminus[0,g(n))$ for only finitely many $n$, and in a finite set each time. So $A\cap\bigcup_n(B_n\setminus[0,g(n)))$ is finite, and $\mathcal D$ is not totally bounded with respect to $\mathcal B$.

This agrees with the existence result under $\mathfrak b=\mathfrak c$ that the chapter attributes to Dow. Since $\mathfrak b=\mathfrak c$ is consistent with ZFC (if ZFC is consistent), the corrected statement cannot be refuted in ZFC.

## Has it been done before?

Yes. See the references.

- M. Hrušák, P. Simon, Completely separable MAD families, in: E. Pearl (ed.), Open Problems in Topology II, Elsevier, 2007, pp. 179-184, doi:10.1016/b978-044452208-5/50019-3; definition and Problem 8 on p. 182: https://www.matmor.unam.mx/~michael/reprints_files/completely_separable.pdf
- A. Dow, On MAD families and sequential order, Ann. New York Acad. Sci. 788 (1996), 79-94, doi:10.1111/j.1749-6632.1996.tb36799.x; read in the author's manuscript (Definition 2.2, Question 1, Proposition 2.6): https://webpages.charlotte.edu/adow/Ftp/OnSeqlOrder/seql.ps
- Earlier record of the same defect: topology-by-example, entry TBE-OP-0279, literature scan dated 8 December 2026, merged 9 December 2026: https://github.com/DRMacIver/topology-by-example/pull/148 and https://github.com/DRMacIver/topology-by-example/blob/5f14c9dcac6a0727a240ab62a9802a03be48ab80/notes/open-problems-survey/haiku-literature-scan/README.md
- Earlier correction of the definition: topology-by-example, commit bb2df82f, 9 December 2026: https://github.com/DRMacIver/topology-by-example/commit/bb2df82f4ffa3cda8e55f6e4980d0e9455786ae6 (pull request https://github.com/DRMacIver/topology-by-example/pull/180)
- Lean proof of the corrected statement under CH (read, not compiled by us): topology-by-example, 15 December 2026: https://github.com/DRMacIver/topology-by-example/pull/787
- Earlier Lean refutation of this same Formal Conjectures statement: goldbach-proofs (Open Conjecture Platform), commit b6c0203d, 16 December 2026: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b6c0203d6494b5d7c2c31b5ff594cd2c3f29a06d
- Formal Conjectures, FormalConjectures/Books/OpenProblemsInTopologyII/Chapter19.lean, added 15 December 2026, definition unchanged on 25 December 2026: https://github.com/google-deepmind/formal-conjectures/pull/10267

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51722913603

Checked type:

```lean
Not (Exists fun 𝒜 => OpenProblemsInTopologyII.Chapter19.IsTotallyMAD 𝒜)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
