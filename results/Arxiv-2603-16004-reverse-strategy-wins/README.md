# Ulfarsson's Conjecture 2.9 on the permutation avoidance game: a further Lean proof of a known result

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `Arxiv.«2603.16004».reverse_strategy_wins` in [`FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

In the permutation avoidance game with pattern length $k$, a position is a set of permutations of length $n$, at the start all of them; a move chooses a pattern of length $k$ that occurs in some permutation of the set and removes every permutation containing it, and a player who cannot move loses. The statement is Conjecture 2.9 of H. Ulfarsson's paper arXiv:2603.16004: for every $k \ge 3$ and all sufficiently large $n$, the second player wins by always answering a pattern with its reverse (so this reply is always legal). The Lean definitions follow the paper's, and the file proves the statement for all $n \ge k + 16^k + 1$, also for $k = 2$; the paper itself proves the cases $k = 3$, $n \ge 3$ and $k = 4$, $n \ge 10$.

The conjecture had already been proved in public before this file was made. The earliest complete proof we found is the report "Monotone Blocks and Reverse Replies" in the repository VladimirReshetnikov/ProveIt, dated 20 September 2026 and pushed to GitHub on 24 September 2026, with the smaller bound $n \ge k + (k+1)^2 (k-2)^2 + 1$. A second written proof, with a different decisive step, was pushed to the repository kolinhuang0427/open-math-results on 27 November 2026, and the first Lean proof we found is J. McBee's of 28 November 2026 (a Zenodo preprint and pull request #33812 of lefttosolve2/open-math-agents); at least three more Lean proofs appeared in December 2026. The argument below is essentially that of the September report and of McBee's preprint, with a cruder count, so this file adds neither a new method nor a better bound. We read these three written proofs and found no gap, but as far as we know none of them has been refereed.

## The argument in words

**Setting.** Fix $k \ge 2$ and $n \ge k + 16^k + 1$. Let $S_m$ be the set of permutations of $1, \dots, m$. A permutation $\sigma \in S_n$ contains the pattern $p \in S_k$ if there are positions $x_1 < \dots < x_k$ such that, for all $i, i'$, $p(i) < p(i')$ holds exactly when $\sigma(x_i) < \sigma(x_{i'})$. Otherwise $\sigma$ avoids $p$. The reverse $p^r$ is $p$ read from right to left. We use two facts. First, $\sigma$ contains $q$ if and only if $\sigma^r$ contains $q^r$. Second, $p^r \ne p$, because the first entry of $p^r$ is $p(k) \ne p(1)$.

For a set $P$ of patterns in $S_k$ let $X_P$ be the set of all $\sigma \in S_n$ that avoid every pattern in $P$. Call $P$ reverse-closed if it contains $q^r$ whenever it contains $q$.

**The game.** A pattern $p$ is legal in a position $X \subseteq S_n$ if some member of $X$ contains $p$. Playing $p$ replaces $X$ by the set of its members that avoid $p$. The reverse strategy wins from $X$, with the first player to move, if for every legal $p$ the reply $p^r$ is legal after $p$ has been played, and the reverse strategy wins again from the position after the reply. This recursive definition makes sense because every legal move makes the finite set $X$ smaller.

**Theorem.** The reverse strategy wins from $S_n$.

**Key Lemma.** Let $P$ be reverse-closed and suppose that some $\sigma \in X_P$ contains $p$. Then some $\tau \in X_P$ avoids $p$ and contains $p^r$.

**The Key Lemma implies the Theorem** (Lean: `reverse_wins`). By induction on the number of patterns in $S_k$ that are not in $P$, we show that the reverse strategy wins from $X_P$ for every reverse-closed $P$. The Theorem is the case where $P$ is empty. Let $p$ be legal in $X_P$. By the Key Lemma the reply $p^r$ is legal after $p$. The position after the reply is $X_{P'}$, where $P'$ consists of $P$, $p$ and $p^r$. The set $P'$ is reverse-closed. It is larger than $P$, because some member of $X_P$ contains $p$ and so $p$ is not in $P$. The induction hypothesis therefore applies to $P'$. If no pattern is legal, the first player has already lost.

**Proof of the Key Lemma. Step 1: a monotone run in one cell** (Lean: `exists_cell`, `es`, `exists_run`). Let $A$ be the set of the $k$ positions of an occurrence of $p$ in $\sigma$. The cell of a position $x$ outside $A$ is the pair consisting of the set of all $s \in A$ with $s < x$ and the set of all $s \in A$ with $\sigma(s) < \sigma(x)$. There are at most $2^k \cdot 2^k = 4^k$ cells, and there are $n - k > 16^k = 4^k \cdot 4^k$ positions outside $A$. So some cell contains a set $C$ of more than $4^k$ positions.

We need a weak form of the Erdős–Szekeres theorem: among any $2^{a+b}$ positions there are $a$ along which $\sigma$ increases or $b$ along which $\sigma$ decreases. This is trivial if $a = 0$ or $b = 0$. Otherwise use induction on $a + b$. Remove the leftmost position $x$ and split the other positions, at least $2^{a+b} - 1$ of them, according to whether their value is above or below $\sigma(x)$. One of the two parts has at least $2^{a+b-1}$ positions. If it is the upper part, apply the claim for $(a-1, b)$ and, if this gives an increasing sequence, put $x$ in front of it. If it is the lower part, apply the claim for $(a, b-1)$ and, if this gives a decreasing sequence, put $x$ in front of it.

With $a = b = k$ this gives positions $y_1 < \dots < y_k$ in $C$ along which $\sigma$ is monotone. Put $j = y_1$. Since all $y_i$ lie in the same cell, the following holds for every $s \in A$ and every $i$: $s < y_i$ exactly when $s < j$, and $\sigma(s) < \sigma(y_i)$ exactly when $\sigma(s) < \sigma(j)$.

**Step 2: the permutations $\tau_B$** (Lean: `realize`, `occ_contains`, `le_of_full`). For a subset $B$ of $A$ let $\tau_B \in S_n$ be the permutation whose diagram has the points $(s, \sigma(s))$ with $s \in B$ and, in a very small square around $(j, \sigma(j))$, a monotone run of $n - |B|$ further points. The run is increasing if $\sigma$ increases along $y_1, \dots, y_k$, and decreasing otherwise. It has at least $n - k \ge k$ points.

Choose $k$ entries of $\tau_B$ and number them from left to right. Let $\alpha(t) = s$ if the $t$-th entry is the point over $s \in B$, and $\alpha(t) = j$ if it belongs to the run. The map $\alpha$ from $1, \dots, k$ to $B$ together with $j$ is weakly increasing and takes each value in $B$ at most once. It determines the pattern of the chosen entries: two entries with different values of $\alpha$ compare in height as $\sigma$ does at these two positions, and two entries of the run compare according to the direction of the run. Conversely, every weakly increasing map $\alpha$ that takes each value in $B$ at most once arises in this way, because the run has at least $k$ points.

(a) Every pattern of length $k$ contained in $\tau_B$ is contained in $\sigma$. To see this, replace the $t$-th chosen entry by the point of $\sigma$ at position $\alpha(t)$ if $\alpha(t) \in B$, and at position $y_t$ if $\alpha(t) = j$. By the last remark in Step 1, all comparisons between a point over $B$ and a point of the run are preserved. The comparisons inside the run are preserved because $\sigma$ is monotone along $y_1, \dots, y_k$ in the same direction. In particular $\tau_B \in X_P$.

(b) Any two choices of $k$ entries that both use all points over $B$ form the same pattern. Indeed, both maps $\alpha$ take each value in $B$ exactly once and the value $j$ exactly $k - |B|$ times, and a weakly increasing sequence is determined by how often it takes each value.

**Step 3: a smallest $B$** (Lean: `core`). Some $\tau_B$ with $B \subseteq A$ contains $p$ or $p^r$, since the points over $A$ in $\tau_A$ form $p$. Among all such $B$ take one with the fewest elements. Then every occurrence of $p$ or of $p^r$ in $\tau_B$ uses all points over $B$: if one missed the point over $s$, the same map $\alpha$ would describe an occurrence of the same pattern in $\tau_{B'}$, where $B'$ is $B$ without $s$, and $B$ would not be smallest. If $\tau_B$ contained both $p$ and $p^r$, then (b) would give $p = p^r$, which is false. So $\tau_B$ contains exactly one of $p$ and $p^r$.

**Step 4: reversal** (Lean: `key`). If $\tau_B$ contains $p^r$ but not $p$, take $\tau = \tau_B$. By (a) it lies in $X_P$. If $\tau_B$ contains $p$ but not $p^r$, take $\tau = (\tau_B)^r$. It contains $p^r$ and avoids $p$. It also avoids every $q \in P$: otherwise $\tau_B$ would contain $q^r$, which is in $P$, contrary to (a). This proves the Key Lemma, and with it the Theorem, with threshold $n_0(k) = k + 16^k + 1$.

**Remark (not in the Lean file).** The count in Step 1 is generous. The cell of $x$ is determined by the number of points of $A$ to the left of $x$ and the number of points of $A$ below it, so there are at most $(k+1)^2$ cells. By the sharp Erdős–Szekeres theorem, $(k-1)^2 + 1$ positions in one cell are enough. The same proof then works for $n \ge k + (k^2-1)^2 + 1$, which is the bound in McBee's preprint. The report of September 2026 handles the two monotone patterns separately, needs a run of only $k - 1$ points for the other patterns, and so reaches $n \ge k + (k+1)^2 (k-2)^2 + 1$ for $k \ge 3$.

## Has it been done before?

Yes. See the references.

- H. Ulfarsson, A Permutation Avoidance Game with Reverse Replies and Monotone Traps, arXiv:2603.16004v1 (March 2026): Definition 1.1 (the game), Theorem 2.5 (k = 3), Conjecture 2.9, Theorem 6.13 (k = 4, n ≥ 10). https://arxiv.org/abs/2603.16004
- Earliest complete proof found: Monotone Blocks and Reverse Replies: An elementary proof of the large-order permutation-avoidance conjecture, AI-assisted research report in the repository VladimirReshetnikov/ProveIt, dated 20 September 2026, pushed 24 September 2026 (written proof, no proof assistant). https://github.com/VladimirReshetnikov/ProveIt/tree/d1782d478131c72efa070ef882f27d74935f1abe/SetTheory/Cardinals/docs/reports/enumerative-combinatorics/reverse-reply-avoidance-game
- Second written proof, by a different argument for the decisive step: repository kolinhuang0427/open-math-results, 27 November 2026. https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/ulfarsson-2603.16004-conj1/PROOF.md
- J. McBee, The Reverse-Reply Strategy Wins the Permutation Avoidance Game for All Pattern Lengths: Grid-Cell Erdős–Szekeres Extraction, Minimal-Support Block Inflation, and a Lean 4 Proof, Zenodo preprint, 28 November 2026. https://doi.org/10.5281/zenodo.24662322
- First Lean proof found (McBee), merged 28 November 2026; its statement records positions by the set of forbidden patterns and is equivalent to the one here. https://github.com/lefttosolve2/open-math-agents/pull/33812
- Lean proof in the Goldbach project (CGandGameEngineLearner/goldbach-proofs), merged 16 December 2026. https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11643
- Lean proof in the repository seryn33/wowii-lean, 17 December 2026 (credits McBee). https://github.com/seryn33/wowii-lean/blob/d35ba6e619dc6031ca1354801888c6b8463ff700/wave2/Arxiv_2603_16004_reverse_proof.lean
- Written proof in the repository Caleshu/math-conjectures, 18 December 2026. https://github.com/Caleshu/math-conjectures/blob/41534303ceab2b9314d0fe833681bcad10a8b367/ResearchNotes/PermutationAvoidanceReverseStrategy.md
- Lean proof in the repository Presencis-com/formal-proofs (24 December 2026), Palomar registry entry PALOMAR-2026-12-25-000073, registered 25 December 2026. https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073
- Formal Conjectures: the statement was added by pull request #9865 (merged 15 December 2026) and was still tagged as open on 25 December 2026; pull request #11865, opened that day, proposes to mark it as solved. https://github.com/google-deepmind/formal-conjectures/pull/11865

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51729522869

Checked type:

```lean
∀ (k : Nat),
  instLENat.le 3 k → Exists fun n₀ => ∀ (n : Nat), GE.ge n n₀ → Arxiv.«2603.16004».ReverseStrategyWins n k Set.univ
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
