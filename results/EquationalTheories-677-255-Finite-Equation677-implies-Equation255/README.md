# Equation 677 does not imply Equation 255 in finite magmas (known order-377 counterexample)

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `EquationalTheories_677_255.Finite.Equation677_implies_Equation255` in [`FormalConjectures/Other/EquationalTheories_677_255.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Other/EquationalTheories_677_255.lean) (tagged `research open` at commit `5f2098d`). It is disproved here in Lean.

## What was shown

Equation 677 is the law $x = y \diamond (x \diamond ((y \diamond x) \diamond y))$ and Equation 255 is the law $x = ((x \diamond x) \diamond x) \diamond x$. Problem 8.1 of the Equational Theories Project paper ([arXiv:2512.07087](https://arxiv.org/abs/2512.07087)) asks whether every finite magma that satisfies the first law also satisfies the second. The formal statement asserts that it does, with both laws written exactly as in that project and finiteness as the only other hypothesis; its disproof is therefore a negative answer to the problem as posed and uses no edge case of the formalization. The disproof exhibits a magma on 377 elements that satisfies Equation 677 for all pairs and violates Equation 255.

The result is not new, and the docstring of the formal statement already links it, although the statement is still tagged as open. The counterexample is due to GitHub user lukasimons, who published it on 7 December 2026 in [issue 1538](https://github.com/teorth/equational_theories/issues/1538) of teorth/equational_theories (found with AI assistance and verified there by exhaustive computation); the model used here is the same one, since the two multiplication tables agree in every entry. Lean proofs were public before this one as well: [pull request 1544](https://github.com/teorth/equational_theories/pull/1544) by GitHub user vlad902, merged on 9 December 2026, uses a counterexample of order 197 that David Renshaw had submitted to the [Equation 677 Database](https://eq677.icarm.cloud/magma/d0485e24491000377179b7f66405af09), and GitHub user AItoBit published a [check of the order-377 table](https://github.com/AItoBit/Formal-Conjectures-825/tree/fa808f5afb89ff3f586fc25fbef218e385816383) on 15 December 2026. What is added here is one more machine-checked proof, which uses the symmetry of the model so that the kernel evaluates Equation 677 at 3,393 pairs instead of all 142,129.

## The argument in words

**The model.** Let $G=\mathbb Z/11\times\mathbb Z/5\times\mathbb Z/5$, $A=\mathbb Z/7\times\mathbb Z/11$, $B=\mathbb Z/5\times\mathbb Z/5$ and $M=G\sqcup A\sqcup B$, so $|M|=275+77+25=377$. The group $G$ acts on $M$: the element $g=(s,v,w)$ acts on $G$ by translation, on $A$ by $(j,t)\mapsto(j,s+t)$, and on $B$ by translation by $(v,w)$. There are nine orbits, with representatives $0_G$, the seven points $(j,0)\in A$, and $0_B$.

**The operation.** It is given by the rows $x\mapsto y\diamond x$ of the nine representatives $y$. The row of a translate is defined by $(g\cdot y)\diamond x=g\cdot(y\diamond(g^{-1}\cdot x))$.

- Inside $A$: $(j,s)\diamond(k,t)=(4j+k, 2t-s)$. Inside $B$: $u\diamond u'=2u-u'$.
- All other products come from tables with 493 entries in total: the full row of $0_G$ (377 entries), the products $(j,0)\diamond(s,0,0)$ (77) and $(j,0)\diamond 0_B$ (7), and the products $0_B\diamond(0,v,w)$ (25) and $0_B\diamond(k,0)$ (7). The rest of the rows of $(j,0)$ and $0_B$ follows by translating with the stabiliser of the representative.

**Step 1: the operation commutes with the action.** For all $g\in G$ and $x,y\in M$ we have $(g\cdot y)\diamond(g\cdot x)=g\cdot(y\diamond x)$. This is a short calculation for $y$ in each of the three parts. It uses that the row of $(j,0)$ commutes with the translations $(0,v,w)$, which fix $(j,0)$, and that the row of $0_B$ commutes with the translations $(s,0,0)$, which fix $0_B$.

**Step 2: Equation 677 holds.** Let $P(y,x)$ be the statement $y\diamond(x\diamond((y\diamond x)\diamond y))=x$. By Step 1, $P(y,x)$ implies $P(g\cdot y,g\cdot x)$. Every element of $M$ is a translate of one of the nine representatives, so it is enough to check $P(y_0,x)$ for each representative $y_0$ and each $x\in M$. These are $9\cdot 377=3393$ pairs. The Lean kernel evaluates them all; `native_decide` is not used and no extra axiom is needed.

**Step 3: Equation 255 fails.** At $0=0_G$ the tables give $0\diamond 0=(5,2,0)$, then $(5,2,0)\diamond 0=(0,1,0)$, then $(0,1,0)\diamond 0=(6,4,0)$. Hence $((0\diamond 0)\diamond 0)\diamond 0\ne 0$.

So $M$ is a finite magma that satisfies Equation 677 but not Equation 255, and the implication is false.

**Where the tables come from (not part of the Lean proof).** The file takes the tables as data. In issue 1538 the products inside $A$ and inside $B$ are the formulas above, the products $y\diamond(y+d)$ with $y\in G$ are prescribed directly for 33 differences $d\in G$, and all other products come from the $G$-translates of 23 five-point configurations $Q_0,\dots,Q_4$ with $Q_i\diamond Q_j=Q_{2i-j}$ for $i\ne j$, indices modulo 5. On such a configuration Equation 677 is automatic: for $y=Q_i$ and $x=Q_{i+h}$ with $h\ne 0$ one gets $y\diamond x=Q_{i-h}$, then $(y\diamond x)\diamond y=Q_{i-2h}$, then $x\diamond Q_{i-2h}=Q_{i-h}$, and finally $y\diamond Q_{i-h}=Q_{i+h}=x$. A separate computation outside Lean confirmed that the table defined in the file is identical to the one in the issue, that Equation 677 holds for all 142,129 pairs, and that Equation 255 fails exactly at the 275 points of $G$.

## Has it been done before?

Yes. See the references.

- First counterexample (order 377, 7 December 2026), by GitHub user lukasimons: [teorth/equational_theories, issue 1538](https://github.com/teorth/equational_theories/issues/1538)
- Lean proof in the source project (order 197, merged 9 December 2026), by GitHub user vlad902: [teorth/equational_theories, pull request 1544](https://github.com/teorth/equational_theories/pull/1544)
- The order-197 magma used there, submitted by David Renshaw on 7 December 2026: [Equation 677 Database](https://eq677.icarm.cloud/magma/d0485e24491000377179b7f66405af09)
- Lean proof for the same order-377 table by evaluation of all pairs (15 December 2026), by GitHub user AItoBit: [AItoBit/Formal-Conjectures-825](https://github.com/AItoBit/Formal-Conjectures-825/tree/fa808f5afb89ff3f586fc25fbef218e385816383)
- Lean disproof of the same formal statement with the order-197 table (21 December 2026): [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/1cd8ff0b9e72b8f20da0f36dc2e46e2536ad46b2/proofs/EquationalTheories_677_255.Finite.Equation677_implies_Equation255.lean)
- Discussion thread of the source project, where a kernel-checked Lean proof using the structure of the order-377 model was already reported on 7 December 2026: [Lean Zulip](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/FINITE.3A.20677.20-.3E.20255)
- Smaller counterexamples are known; the smallest one listed in late December 2026 has order 139: [Equation 677 Database, counterexamples](https://eq677.icarm.cloud/counterexamples)
- Source of the problem: Problem 8.1 in The Equational Theories Project: Advancing Collaborative Mathematical Research at Scale, [arXiv:2512.07087](https://arxiv.org/abs/2512.07087). The project recorded the negative answer in its paper source on 7 December 2026: [pull request 1539](https://github.com/teorth/equational_theories/pull/1539)
- Background on Equation 677: [chapter in the blueprint of the source project](https://teorth.github.io/equational_theories/blueprint/677-chapter.html)
- The links to both models were added to the docstring of the formal statement in [Formal Conjectures, pull request 10579](https://github.com/google-deepmind/formal-conjectures/pull/10579) (15 December 2026)

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51726083250

Checked type:

```lean
Not
  (∀ (G : Type) (x : EquationalTheories_677_255.Magma G),
    Finite G → EquationalTheories_677_255.Equation677 G → EquationalTheories_677_255.Equation255 G)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
