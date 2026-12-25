# Visibly pushdown subsets of groups are recognisable: a further Lean proof of Conjecture 1 of Ciobanu and Turaev

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `Arxiv.«2604.22375».isRegular_preimage_of_isVPL` in [`FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

Let $G$ be a group with a finite generating set $X$, let $\Sigma$ consist of two formal letters $x, x^{-1}$ for each $x\in X$, and let $\pi:\Sigma^*\to G$ be the evaluation map. The theorem says: if $S\subseteq G$ and the full preimage $\pi^{-1}(S)$ is a visibly pushdown language for some split of $\Sigma$ into call, internal and return letters, then $\pi^{-1}(S)$ is regular, that is, $S$ is recognisable. This is Conjecture 1 of Ciobanu and Turaev ([arXiv:2604.22375](https://arxiv.org/abs/2604.22375), DLT 2026), who proved it for every split that is not symmetric (their Theorem 2). We compared the Lean definitions with the paper (two distinct formal letters per generator; nondeterministic automata without $\varepsilon$-moves; a call pushes one symbol; a return on the empty stack reads the bottom marker and leaves it; acceptance by final state, whatever the stack holds) and found no discrepancy; the proof uses no edge case of the formal statement, and it does not need $X$ or the stack alphabet to be finite. The result is not new: the earliest proof we found, a written proof together with a Lean 4 formalisation, was pushed to [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/tree/5697c5af6a422ea6ded896ee2808414308178443/targets/ciobanu-2604.22375-conj1) on 27 November 2026, and Case B below is a variant of its main argument. Later came a Lean proof by periodicity along a return letter in [Jac0xb/vpl-recognisable-conjecture-lean](https://github.com/Jac0xb/vpl-recognisable-conjecture-lean) (28 November 2026); the two-case argument formalised here, written out in [issue #38055 of the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/issues/38055) (2 December 2026) and formalised for this same statement in [lukeivers/visibly-pushdown-groups-lean4](https://github.com/lukeivers/visibly-pushdown-groups-lean4) (12 December 2026); and a Lean proof by raidwaleed, again by periodicity, in [Formal Conjectures pull request #10492](https://github.com/google-deepmind/formal-conjectures/pull/10492) (14 December 2026), registered as [PALOMAR-2026-12-18-000115](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000115). We checked these Lean sources for gaps and placeholders and found none, but did not rebuild them; the present entry is a later machine-checked proof and claims no priority.

## The argument in words

Let $M$ be a visibly pushdown automaton with finite state set $Q$ that accepts $L=\pi^{-1}(S)$, for an arbitrary split of $\Sigma$. For a word $u$ put $u^{-1}L=\{v: uv\in L\}$. By the Myhill–Nerode theorem it is enough to show that only finitely many languages $u^{-1}L$ occur. Let $R(u)\subseteq Q$ be the set of states in which a run of $M$ on $u$, from an initial state and the empty stack, can end, whatever the stack then holds. For $g\in G$ and $Z\subseteq G$ write $g^{-1}Z=\{y: gy\in Z\}$; then $u^{-1}L=\pi^{-1}(\pi(u)^{-1}S)$.

**Case A: some letter $a$ and its formal inverse $\bar a$ are both call letters.** Let $u,v\in\Sigma^*$ and $p=(a\bar a)^{|v|+1}$. Since $\pi(p)=1$, we have $uv\in L$ if and only if $upv\in L$. Reading $p$ only pushes, and it pushes $2|v|+2$ symbols; reading $v$ afterwards pops at most $|v|$ symbols. So a run on $pv$ never reads the stack left by $u$, and whether $pv$ is accepted from a configuration $(q,s)$ depends only on $q$. Hence $uv\in L$ if and only if $pv$ is accepted from some $q\in R(u)$ with empty stack. The word $p$ depends only on $v$, so $u^{-1}L$ is determined by $R(u)$, and there are at most $2^{|Q|}$ such languages.

**Case B: no letter and its formal inverse are both call letters.** Let $N\subseteq G$ be the set of values $\pi(u)$ of words $u$ without call letters; it is a submonoid. After such a word the stack is empty, so $u^{-1}L$ is determined by $R(u)$. As $\pi$ is surjective, $Z\mapsto\pi^{-1}(Z)$ is injective on subsets of $G$, and therefore the family $F=\{g^{-1}S: g\in N\}$ is finite, with at most $2^{|Q|}$ members. For $h\in N$ the map $Z\mapsto h^{-1}Z$ sends $g^{-1}S$ to $(gh)^{-1}S$, so it maps $F$ into $F$. It is injective and $F$ is finite, so it permutes $F$, and its inverse $Z\mapsto hZ$ also maps $F$ into $F$. The elements $g\in G$ for which both $Z\mapsto g^{-1}Z$ and $Z\mapsto gZ$ map $F$ into $F$ form a subgroup of $G$ that contains $N$. For every $x\in X$ at least one of the letters $x,x^{-1}$ is not a call letter, so $x$ or $x^{-1}$ lies in $N$; hence this subgroup is all of $G$. Since $S\in F$, every $g^{-1}S$ with $g\in G$ lies in $F$. So there are only finitely many languages $u^{-1}L=\pi^{-1}(\pi(u)^{-1}S)$.

In both cases $L$ is regular. Every symmetric split, the case the paper leaves open, falls under Case B. Case A is already covered by the paper's Theorem 2, whose proof uses a similar padding; elsewhere that proof uses words after which the stack is empty, for splits where these represent every element of $G$, whereas Case B only needs such words to generate $G$ as a group. The proof of 27 November 2026 applies the argument of Case B to every split with a return letter, using all words after which the stack is empty (those in which every suffix has at least as many return letters as call letters) instead of the words without call letters.

## Has it been done before?

Yes. See the references.

- L. Ciobanu, D. Turaev, Visibly Pushdown Languages in Groups, arXiv:2604.22375v1 (24 April 2026): Definitions 1 and 5, Theorem 2 (numbered 3.1 in the HTML version) and Conjecture 1; published in Developments in Language Theory (DLT 2026), LNCS, pp. 103–116, https://doi.org/10.1007/978-3-032-28404-4_8. https://arxiv.org/abs/2604.22375
- GitHub account kolinhuang0427, open-math-results, target ciobanu-2604.22375-conj1: written proof and Lean 4 proof of Conjecture 1, commit 5697c5a, pushed 27 November 2026 (earliest proof found). https://github.com/kolinhuang0427/open-math-results/tree/5697c5af6a422ea6ded896ee2808414308178443/targets/ciobanu-2604.22375-conj1 ; Lean source: https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/Ciobanu260422375Conj1.lean
- GitHub account Jac0xb, vpl-recognisable-conjecture-lean: Lean 4 proof of Conjecture 1 by periodicity along a return letter, 28 November 2026. https://github.com/Jac0xb/vpl-recognisable-conjecture-lean
- the-omega-institute/trureturing, issue #38055, opened by GitHub account ElonSG on 2 December 2026: written proof by the same two-case argument. https://github.com/the-omega-institute/trureturing/issues/38055
- GitHub account lukeivers, visibly-pushdown-groups-lean4: Lean 4 proof of the same formal statement by the same two-case argument, 12 December 2026. https://github.com/lukeivers/visibly-pushdown-groups-lean4
- GitHub account raidwaleed, Formal Conjectures pull request #10492, opened 14 December 2026: Lean 4 proof by periodicity along a return letter. https://github.com/google-deepmind/formal-conjectures/pull/10492 ; registered as PALOMAR-2026-12-18-000115, https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000115 ; source: https://github.com/raidwaleed/ciobanu-turaev-vpl-groups
- R. Alur, P. Madhusudan, Visibly pushdown languages, STOC 2004, pp. 202–211. https://doi.org/10.1145/1007352.1007390

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51727154506

Checked type:

```lean
∀ {G : Type u_1} [inst : Group G] (X : Set G),
  X.Finite →
    Eq (Subgroup.closure X) Subgroup.instTop.top →
      ∀ (S : Set G), (Arxiv.«2604.22375».preimage X S).IsVPL → (Arxiv.«2604.22375».preimage X S).IsRegular
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
