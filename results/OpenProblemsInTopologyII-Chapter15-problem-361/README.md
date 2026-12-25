# Weak approximation by points in C_k(X) for Polish X: a further Lean proof

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `OpenProblemsInTopologyII.Chapter15.problem_361` in [`FormalConjectures/Books/OpenProblemsInTopologyII/Chapter15.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter15.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

Write $C_k(X)$ for the space of continuous functions $X \to \mathbb{R}$ with the compact-open topology. The theorem says that for every Polish space $X$ the space $C_k(X)$ has weak approximation by points (WAP, also called the weakly Whyburn property): every set $A \subseteq C_k(X)$ that is not closed has a subset $B$ whose closure contains exactly one point outside $A$. This answers yes, for all Polish $X$, to the question asked by Gruenhage and Tamano in 2005 and repeated as Problem 6 of Gruenhage's chapter in *Open Problems in Topology II*; we compared the formal statement with both texts, and it uses the same definition and adds no hypothesis. (The formal file numbers the problem 361 and still tags it as open; the copy of the book that we consulted numbers it 350.)

This is not the first proof. A Lean proof of the same statement was accepted by the Goldbach project on 16 December 2026 (repository goldbach-proofs, file BookProblem361.lean, contributor kamyururi), and Yoshito Ishiki's repository lean-compact-open-function-spaces, released on 23 December 2026, proves more: every subspace of $C_k(X, E)$ has WAP when $X$ is Polish and $E$ is separable metric. The proof given here was checked on 25 December 2026 and has the same outline as the Goldbach proof, so we claim neither priority nor independence. We read the Lean sources of both earlier proofs but did not rebuild them, and 16 December 2026 is only the earliest date that we found: the search was not exhaustive, and its last queries could not be run because the search quota was used up.

## The argument in words

**Theorem.** Let $X$ be a Polish space and let $A \subseteq C_k(X)$ be a set that is not closed. Then there are $B \subseteq A$ and $h \in C_k(X)$ with $\overline{B} \setminus A = \lbrace h \rbrace$.

**Setup.** If $X$ is empty, then $C_k(X)$ has one point, all its subsets are closed, and there is nothing to prove. Let $X$ be nonempty, let $d$ be a complete metric for $X$, and let $q_0, q_1, \dots$ be a dense sequence in $X$. Fix $f \in \overline{A} \setminus A$. For compact $K \subseteq X$ and $\varepsilon > 0$ let $N(K,\varepsilon)$ be the set of all $g \in C_k(X)$ with $|g(x) - f(x)| < \varepsilon$ for all $x \in K$. These sets form a neighbourhood base at $f$, because the compact-open topology is the topology of uniform convergence on compact sets. Points of $C_k(X)$ are closed.

Let $Z = [0,1]^{\mathbb{N}}$, which is compact, and let $\rho$ be a metric for its topology. Put $s(t) = 1/(1 + e^{-t})$ and define $j : C_k(X) \to Z$ by $j(g) = (s(g(q_0)), s(g(q_1)), \dots)$. The map $j$ is continuous, since evaluation at a point is continuous. It is injective, since $s$ is injective and a continuous function is determined by its values on a dense set.

Suppose that the theorem fails for $A$:

(H) there is no $B \subseteq A$ for which $\overline{B} \setminus A$ has exactly one point.

Call a set $F \subseteq C_k(X)$ small if $\overline{F} \subseteq A$. Subsets and finite unions of small sets are small. Say that $F$ meets a filter $\ell$ on $C_k(X)$ if $F \cap L \neq \emptyset$ for every $L \in \ell$. The goal is a small set $G$ with $f \in \overline{G}$. Then $f \in A$, which is a contradiction.

**Lemma 1 (gluing).** Assume (H). Let $\ell_0, \ell_1, \dots$ be filters on $C_k(X)$ and let $F_0, F_1, \dots$ be small sets such that $F_m$ meets $\ell_m$ for every $m$. Then there are a small set $G$ and indices $m_0 < m_1 < \cdots$ such that $G$ meets $\ell_{m_i}$ for every $i$.

Proof. For every $m$ choose an ultrafilter $u_m$ on $C_k(X)$ that contains $\ell_m$ and has $F_m$ as a member. This is possible because $F_m$ meets $\ell_m$. Since $Z$ is compact, the image of $u_m$ under $j$ converges to a point $z_m \in Z$. Choose $m_0 < m_1 < \cdots$ such that the points $z_{m_i}$ converge to some $z \in Z$. Let $P_i$ be the set of all $g \in F_{m_i}$ with $\rho(j(g), z_{m_i}) < 1/(i+1)$, and let $G$ be the union of all $P_i$. Then $P_i \in u_{m_i}$, and $G \subseteq A$.

The set $G$ meets $\ell_{m_i}$: if $L \in \ell_{m_i}$, then $L \cap P_i$ belongs to $u_{m_i}$, so it is not empty.

The set $G$ is small. To see this, let $y \in \overline{G} \setminus A$. For every $k$ the union of $P_0, \dots, P_{k-1}$ is small, so $y$ is not in its closure. Hence $y$ is in the closure of $T_k = \bigcup_{i \ge k} P_i$. Given $\delta > 0$, choose $k$ such that $\rho(z_{m_i}, z) + 1/(i+1) < \delta$ for all $i \ge k$. Then $\rho(j(g), z) < \delta$ for all $g \in T_k$, and so $\rho(j(y), z) \le \delta$ by continuity of $j$. As $\delta$ was arbitrary, $j(y) = z$. Since $j$ is injective, $\overline{G} \setminus A$ has at most one point. By (H) it does not have exactly one point, so it is empty. ∎

**Lemma 2 (localisation).** Assume (H). For every $\varepsilon > 0$ there is a small set $F$ such that $F \cap N(K,\varepsilon) \neq \emptyset$ for every compact $K \subseteq X$.

Proof. Fix $\varepsilon$. Call a set $W \subseteq X$ good if there is a small set $F$ such that $F \cap N(K,\varepsilon) \neq \emptyset$ for every compact $K \subseteq W$. Since $N(K,\varepsilon) \cap N(K',\varepsilon) = N(K \cup K', \varepsilon)$, the sets $N(K,\varepsilon)$ with $K \subseteq W$ compact form a base of a filter $\ell(W)$, and the condition on $F$ says that $F$ meets $\ell(W)$. We must show that $X$ is good. Suppose that it is not.

For $n, m \ge 0$ let $C(n,m)$ be the union of the closed balls of radius $1/(n+1)$ around $q_0, \dots, q_m$. This set is closed and grows with $m$. Every compact $K \subseteq X$ lies in $C(n,m)$ for all large $m$, because finitely many of the open balls of radius $1/(n+1)$ around the points $q_i$ cover $K$.

Step 1. If $W$ is not good, then for every $n$ there is an $m$ such that $W \cap C(n,m)$ is not good. Otherwise there is an $n$ such that for every $m$ the set $W \cap C(n,m)$ is good, that is, some small set $F_m$ meets $\ell(W \cap C(n,m))$. Lemma 1 gives a small set $G$ and $m_0 < m_1 < \cdots$ such that $G$ meets $\ell(W \cap C(n,m_i))$ for every $i$. Every compact $K \subseteq W$ lies in $W \cap C(n,m_i)$ for large $i$, so $G \cap N(K,\varepsilon) \neq \emptyset$. Thus $W$ is good, a contradiction.

Step 2. By Step 1 there are sets $W_0 = X$ and $W_{n+1} = W_n \cap C(n, k_n)$, with suitable $k_n$, none of which is good. They are closed and decreasing, and $W_{n+1}$ is covered by finitely many closed balls of radius $1/(n+1)$. Let $W_\infty = \bigcap_n W_n$.

Step 3. Every ultrafilter $u$ on $X$ that contains all the sets $W_n$ converges to a point of $W_\infty$. Indeed, for every $n$ one of the finitely many closed balls of radius $1/(n+1)$ that cover $W_{n+1}$ belongs to $u$. So $u$ is a Cauchy filter, and it converges because $d$ is complete. The limit is in every $W_n$ because $W_n$ is closed. In particular $W_\infty$ is compact. (It may be empty.)

Step 4. Some $W_n$ is good, which contradicts Step 2. Since $W_\infty$ is compact and $f \in \overline{A}$, there is an $a \in A \cap N(W_\infty, \varepsilon)$. We claim that for some $n$ we have $|a(x) - f(x)| < \varepsilon$ for all $x \in W_n$. Otherwise choose for every $n$ a point $x_n \in W_n$ with $|a(x_n) - f(x_n)| \ge \varepsilon$, and an ultrafilter $u$ on $X$ that contains all the tails $\lbrace x_k : k \ge n \rbrace$. The sets $W_n$ decrease, so $u$ contains all of them, and by Step 3 it converges to some $x \in W_\infty$. By continuity $|a(x) - f(x)| \ge \varepsilon$, which contradicts $a \in N(W_\infty, \varepsilon)$. For the $n$ in the claim, the set $\lbrace a \rbrace$ is small, because points are closed and $a \in A$, and $a \in N(K,\varepsilon)$ for every compact $K \subseteq W_n$. So $W_n$ is good. ∎

**End of the proof.** For $k \ge 0$ let $F_k$ be the small set that Lemma 2 gives for $\varepsilon = 1/(k+1)$, and let $\ell_k$ be the filter with base $N(K, 1/(k+1))$, where $K$ runs over the compact subsets of $X$. Then $F_k$ meets $\ell_k$. By Lemma 1 there are a small set $G$ and $k_0 < k_1 < \cdots$ such that $G \cap N(K, 1/(k_i+1)) \neq \emptyset$ for every $i$ and every compact $K \subseteq X$. Given a compact $K$ and $\delta > 0$, choose $i$ with $1/(k_i+1) < \delta$. Then $G \cap N(K,\delta) \neq \emptyset$. Hence $f \in \overline{G} \subseteq A$, which contradicts $f \notin A$. So (H) is false, which is the theorem. ∎

**Where the hypotheses are used.** Separability gives the map $j$ and the covering of compact sets by the sets $C(n,m)$. Completeness is used in Step 3. Step 4 needs the compact-open topology and not just pointwise convergence, because one $a \in A$ has to be close to $f$ on all of $W_\infty$, which can be infinite.

**What the proof does not give.** The argument is by contradiction, so it produces neither $B$ nor the exceptional point $h$. It does not show that a prescribed $f \in \overline{A} \setminus A$ can serve as $h$. That stronger property (AP) fails for $C_k(X)$ whenever $X$ is metrizable and not locally compact (Gruenhage, Tsaban and Zdomskyy, Theorem 2.2). That $C_k(X)$ is an $M_1$-space for Polish $X$ also follows from this theorem and known results on stratifiable spaces, but Tamano proved it already in 2008.

**Relation to the two earlier proofs.** The Goldbach proof has the same outline: it assumes (H), glues countably many small sets, and descends through finite unions of closed balls to a compact set. It uses a countable separating family of subsets of $C_k(X)$ in place of $j$, and codes in $\mathbb{N}^{\mathbb{N}}$ in place of filters. Ishiki's proof is different: for $f \in \overline{A} \setminus A$ it finds $S \subseteq A$ with $f \in \overline{S}$ such that $\overline{S}$ is countable and scattered, and then it isolates one point of $\overline{S} \setminus A$.

**In the Lean file** Lemma 1 is `combine`, Lemma 2 is `exists_good` (Step 3 is `ultra_conv`), and the end of the proof is `wap`. The smallness of $G$ is proved there with an ultrafilter that converges to $y$ instead of the sets $T_k$. The target statement quantifies over spaces in `Type`. This is no restriction, because every Polish space is homeomorphic to a closed subspace of $\mathbb{R}^{\mathbb{N}}$, and `wap` is proved in every universe.

## Has it been done before?

Yes. See the references.

- Goldbach project: Lean proof of the same statement, `Conjectures.BookProblems.BookProblem361`, contributor kamyururi (model listed as gpt-6.3-astra), accepted 16 December 2026, 06:45 UTC. Source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/068b895968b0258351881f1b1fd1ce4f8a0a2798/lean/Conjectures/BookProblems/BookProblem361.lean . Record: https://www.goldbach.tech/api/v1/submissions/sub_34f0c2a65a6d52ac0ea1d1c11351d4cd
- The same file, republished with a public build and axiom check on 18 December 2026: https://github.com/OurGoldbachProofs/topology-selection-and-covering
- Y. Ishiki, Lean 4 proofs on compact-open function spaces, release v0.1.0, 23 December 2026 (theorems `op3456` and `hereditary_weak_approximation`; Lean code written with OpenAI Codex under his direction): https://github.com/yoshito-ishiki-math/lean-compact-open-function-spaces . Recorded as the solution of TBE-OP-3456 in Topology by Example: https://topologybyexample.com/problems/tbe-op-3456.html
- G. Gruenhage and K. Tamano, If X is σ-compact Polish, then C_k(X) has a σ-closure-preserving base, Topology Appl. 151 (2005), 99–106, https://doi.org/10.1016/j.topol.2003.08.034 (definition of WAP and the question, end of Section 2)
- G. Gruenhage, Are stratifiable spaces M_1?, in E. Pearl (ed.), Open Problems in Topology II, Elsevier, 2007, Chapter 15, 143–150, https://doi.org/10.1016/B978-044452208-5/50015-6 (Problem 6)
- G. Gruenhage, B. Tsaban and L. Zdomskyy, Sequential properties of function spaces with the compact-open topology, Topology Appl. 158 (2011), 387–391, https://arxiv.org/abs/1005.5542 (Theorem 2.2 on the property AP; Question 3.12 on WAP)
- K. Tamano, A base, a quasi-base, and a monotone normality operator for C_k(P), Topology Proc. 32 (2008), 277–290 (not read; cited for C_k(X) being M_1 after Theorem 7.3 of G. Gruenhage's survey Generalized metrizable spaces, http://webhome.auburn.edu/~gruengf/papers/genmetricfinalb.pdf )
- K. Tamano and S. Todorčević, Weak approximation by points in function spaces and in the power of Arens' space, Topology Appl. 377 (2026), 109629, https://doi.org/10.1016/j.topol.2025.109629 (the closest later article that we found; not read, known to us only from metadata and search extracts)

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51729015683

Checked type:

```lean
∀ (X : Type) (x : TopologicalSpace X),
  PolishSpace X →
    ∀ (A : Set (ContinuousMap X Real)),
      Not (IsClosed A) →
        Exists fun B =>
          And (Set.instLE.le B A)
            (Exists fun f => Eq (Set.instSDiff.sdiff (closure B) A) (Set.instSingletonSet.singleton f))
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
