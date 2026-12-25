# The second player wins the permutation avoidance game for every k ≥ 3 and large n (known result)

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `Arxiv.«2603.16004».second_player_wins` in [`FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

In Ulfarsson's game PAP with pattern length $k$, a position is a set $X\subseteq S_n$; a move chooses a pattern $p\in S_k$ contained in some member of $X$ and deletes every member of $X$ that contains $p$; a player who cannot move loses. The statement says that for every $k\ge 3$ there is an $n_0(k)$ such that, for all $n\ge n_0(k)$, the second player wins from the full set $S_n$; this is the second sentence of Conjecture 2.9 of arXiv:2603.16004 ($\mathrm{sg}(S_n,k)=0$ for all large $n$), and the formal definitions agree with Definitions 1.1 and 2.1 there. The accepted proof takes $n_0(k)=k+16^k+1$ and shows, for every $k\ge 2$, that always answering a pattern with its reverse wins; that is the stronger first sentence of the conjecture, a separate statement in the same file, and the two should be counted as one result. The argument is ordinary combinatorics and uses no edge case of the formal statement, which is not trivially true: for $k=4$ the first player wins at $n=6$. The result was already known: the source paper proves $k=3$ ($n\ge 3$) and $k=4$ ($n\ge 10$), and Jon McBee proved the whole conjecture, for all $k\ge 2$ and $n\ge k+(k^2-1)^2+1$, in an unrefereed preprint dated 28 November 2026 (Zenodo, doi 10.5281/zenodo.24662322, Theorem 1.1), with a Lean proof merged the same day in lefttosolve2/open-math-agents (pull request 33812). We read McBee's written proof and found it complete (we did not recompile the outside Lean files); the argument below is essentially the same as his, with cruder counting, and no earlier proof was found in our search. Further public Lean proofs appeared before this entry: kamyururi (16 December), S. De Queiroz (17 December) and S. Brown (24 December 2026, registered as PALOMAR-2026-12-25-000073). Formal Conjectures still tagged the statement as open on 25 December 2026; this entry is one more machine-checked proof of a known result and claims no priority.

## The argument in words

**Conventions.** Write $\sigma\in S_n$ as the word $\sigma(1)\dots\sigma(n)$, or as the set of points $(x,\sigma(x))$. The permutation $\sigma$ *contains* $q\in S_k$ if there are positions $f(1) < \dots < f(k)$ such that $q(t) < q(t')\iff\sigma(f(t)) < \sigma(f(t'))$ for all $t,t'$; otherwise $\sigma$ *avoids* $q$. The reverse of $q$ is $\mathrm{rev}(q)(t)=q(k+1-t)$. For $P\subseteq S_k$ let $\mathrm{Av}_n(P)$ be the set of $\sigma\in S_n$ that avoid every pattern in $P$. A move from a position $X\subseteq S_n$ chooses $p\in S_k$ contained in some member of $X$ and leaves the members of $X$ that avoid $p$. Each move removes at least one permutation, so play ends; a player who cannot move loses. A position is a P-position if the player to move loses, and an N-position if the player to move wins.

**Theorem.** Let $k\ge 2$ and $n > k+16^k$. Starting from $S_n$, the second player wins by answering every $p$ with $\mathrm{rev}(p)$. In particular $S_n$ is a P-position for all $k\ge 3$ and all $n\ge n_0(k):=k+16^k+1$.

**Step 0: reversal.**
(a) $\mathrm{rev}(\mathrm{rev}(q))=q$, and $\sigma$ contains $q$ if and only if $\mathrm{rev}(\sigma)$ contains $\mathrm{rev}(q)$: read the occurrence backwards.
(b) If $k\ge 2$ then $\mathrm{rev}(q)\ne q$, because $\mathrm{rev}(q)(1)=q(k)\ne q(1)$.

**Step 1: main lemma.** *Let $k\ge 2$ and $n > k+16^k$, let $P\subseteq S_k$ be closed under reversal, and suppose some $\sigma\in\mathrm{Av}_n(P)$ contains $p$. Then some $\tau\in\mathrm{Av}_n(P)$ avoids $p$ and contains $\mathrm{rev}(p)$.*

*1a. A crowded cell.* Let $A$ be the set of the $k$ positions of one occurrence of $p$ in $\sigma$. Label each position $x\notin A$ by the pair of sets $\{a\in A: a < x\}$ and $\{a\in A:\sigma(a) < \sigma(x)\}$. There are at most $2^k\cdot 2^k=4^k$ labels, and there are $n-k > 16^k=4^k\cdot 4^k$ positions outside $A$. So more than $4^k$ positions share one label. Positions with the same label lie in the same cell of the grid cut out by the points over $A$: they compare in the same way, in position and in value, with every point over $A$.

*1b. A monotone run in the cell.* Among any $2^{a+b}$ positions there are $a$ on which $\sigma$ increases or $b$ on which $\sigma$ decreases (a weak form of the Erdős–Szekeres theorem). This is trivial if $a=0$ or $b=0$. Otherwise let $x$ be the leftmost position. There are at least $2^{a+b}-1$ others, so at least $2^{a+b-1}$ of them have a larger value than $x$, or at least $2^{a+b-1}$ have a smaller value. In the first case apply induction with $(a-1,b)$ to these positions, and put $x$ in front if an increasing sequence results. The second case is symmetric. With $a=b=k$ and $2^{2k}=4^k$, the crowded cell contains positions $J_1 < \dots < J_k$ on which $\sigma$ is monotone. Let $\varepsilon$ be the direction (increasing or decreasing) and put $j=J_1$.

*1c. The permutations $\tau_S$.* For $S\subseteq A$ let $\tau_S\in S_n$ be the permutation order-isomorphic to the following $n$ points: the points $(s,\sigma(s))$ with $s\in S$, and a run of $n-|S|$ points, monotone of direction $\varepsilon$, inside a very small box around $(j,\sigma(j))$. Each point of the run compares with each $(s,\sigma(s))$ as $(j,\sigma(j))$ does. The run has at least $k$ points, because $|S|\le k$ and $n\ge 2k$.

*1d. The $k$-patterns of $\tau_S$.* Call a map $a:\{1,\dots,k\}\to S\cup\{j\}$ *admissible for $S$* if it is weakly increasing and takes each value in $S$ at most once. An occurrence of $q\in S_k$ in $\tau_S$ gives an admissible map: put $a(t)=s$ if the $t$-th letter is the point over $s\in S$, and $a(t)=j$ if the $t$-th letter lies in the run. This map determines $q$: for $t < t'$ we have $q(t) < q(t')$ if and only if either $\sigma(a(t)) < \sigma(a(t'))$, or $a(t)=a(t')=j$ and $\varepsilon$ is increasing. Conversely, every admissible map comes from an occurrence: use the point over $a(t)$ if $a(t)\in S$, and the $t$-th point of the run if $a(t)=j$. Write $q_a$ for the pattern belonging to $a$. So the $k$-patterns contained in $\tau_S$ are exactly the $q_a$ with $a$ admissible for $S$, and $q_a$ depends on $a$ but not on $S$.

*1e. $\tau_S$ avoids $P$.* Let $a$ be admissible for $S$. In $\sigma$ take the position $a(t)$ if $a(t)\in S$, and the position $J_t$ if $a(t)=j$. All $J_t$ lie in the same cell as $j$, and $\sigma$ is monotone of direction $\varepsilon$ on them. So the chosen positions increase with $t$ and form an occurrence of $q_a$ in $\sigma$. Hence every $k$-pattern of $\tau_S$ occurs in $\sigma$, and $\tau_S\in\mathrm{Av}_n(P)$.

*1f. A smallest $S$.* The permutation $\tau_A$ contains $p$ (use the points over $A$). So we can choose $S\subseteq A$ of least size such that $\tau_S$ contains $p$ or $\mathrm{rev}(p)$. Let $a$ be admissible for $S$ with $q_a\in\{p,\mathrm{rev}(p)\}$. Then $a$ takes every value $s\in S$: otherwise $a$ would be admissible for $S\setminus\{s\}$, and $\tau_{S\setminus\{s\}}$ would contain $q_a$, against the choice of $S$. So $a$ is the weakly increasing word of length $k$ in which each element of $S$ occurs once and $j$ occurs $k-|S|$ times. There is only one such word. Hence $\tau_S$ cannot contain both $p$ and $\mathrm{rev}(p)$, which are different by (b), and so it contains exactly one of them. (The choice $S=A$ would not do in general: $\tau_A$ can contain both.)

*1g. End of the lemma.* If $\tau_S$ contains $\mathrm{rev}(p)$ and not $p$, take $\tau=\tau_S$. If it contains $p$ and not $\mathrm{rev}(p)$, take $\tau=\mathrm{rev}(\tau_S)$. By (a) this $\tau$ contains $\mathrm{rev}(p)$ and avoids $p$, and it avoids $P$ because $P$ is closed under reversal. ∎

*Example.* Let $p=231$, let the run be increasing, and let its cell lie between the first two points of the occurrence in position and between the two lowest points in value. Then $\tau_\emptyset=12\cdots n$ contains neither $231$ nor $132$. The least $S$ consists of the last point alone: $\tau_S=23\cdots n1$ contains $231$ and not $132$. Its reverse $1n\cdots 32$ is the required $\tau$.

**Step 2: the reverse strategy wins.** *Claim: if $n > k+16^k$ and $P\subseteq S_k$ is closed under reversal, then the second player wins from $\mathrm{Av}_n(P)$, with the first player to move, by always answering with the reverse.* Use induction on $k!-|P|$. If the first player has no move, the first player has lost. Otherwise let $p$ be the move. Some $\sigma\in\mathrm{Av}_n(P)$ contains $p$, so $p\notin P$. By Step 1 some permutation in $\mathrm{Av}_n(P)$ that avoids $p$ contains $\mathrm{rev}(p)$, so $\mathrm{rev}(p)$ is a legal answer. The new position is $\mathrm{Av}_n(P\cup\{p,\mathrm{rev}(p)\})$. The set $P\cup\{p,\mathrm{rev}(p)\}$ is closed under reversal and larger than $P$, so the induction hypothesis applies. The case $P=\emptyset$ is the game from $S_n$.

**Step 3: $S_n$ is a P-position.** Let $X$ be a position from which the reverse strategy wins. By induction along the strategy, after any move $p$ from $X$ the answer $\mathrm{rev}(p)$ leads to a P-position. So every move from $X$ leads to an N-position, and $X$ is a P-position. For $X=S_n$ this is the statement. ∎

**Remark on the threshold (not part of the Lean file).** A label in 1a is determined by the number of points of $A$ to the left of $x$ and the number below $x$, so there are at most $(k+1)^2$ labels. By the sharp Erdős–Szekeres theorem, $(k-1)^2+1$ positions in one cell suffice in 1b. With these two changes the same argument works for $n\ge k+(k^2-1)^2+1$, which is McBee's bound: $68$ for $k=3$ and $230$ for $k=4$, against $4100$ and $65541$ here. For $k=3$ and $k=4$ the source paper's ranges $n\ge 3$ and $n\ge 10$ are better than both.

**Where to find the steps in the Lean file.** 1a: `exists_cell`. 1b: `es`, `exists_run`. 1c and 1d: `positions`, `standardize`, `realize`. 1e: `occ_contains`. 1f: `core`, `le_of_full`. 1g: `key`. Step 2: `reverse_wins`. Step 3: `isPPosition_of_reverse`.

## Has it been done before?

Yes. See the references.

- H. Ulfarsson, A Permutation Avoidance Game with Reverse Replies and Monotone Traps, arXiv:2603.16004v1, 16 March 2026 (source; Definitions 1.1 and 2.1, Table 1, Theorem 2.5, Conjecture 2.9, Theorem 6.13). https://arxiv.org/abs/2603.16004
- J. McBee, The Reverse-Reply Strategy Wins the Permutation Avoidance Game for All Pattern Lengths: Grid-Cell Erdős–Szekeres Extraction, Minimal-Support Block Inflation, and a Lean 4 Proof, Zenodo preprint (unrefereed), 28 November 2026, Theorem 1.1. First proof found in our search. https://doi.org/10.5281/zenodo.24662322
- McBee's Lean proof of the reverse-strategy form: lefttosolve2/open-math-agents, pull request 33812, merged 28 November 2026. https://github.com/lefttosolve2/open-math-agents/pull/33812
- kamyururi, Lean proofs of both statements (AvoidanceReverse, AvoidanceSecond), merged 16 December 2026. https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11643 ; copy at https://github.com/OurGoldbachProofs/permutation-avoidance-game
- S. De Queiroz, seryn33/wowii-lean, commit d35ba6e, 17 December 2026, Lean proofs of both statements; credits McBee and claims no novelty. https://github.com/seryn33/wowii-lean/commit/d35ba6e619dc6031ca1354801888c6b8463ff700
- Caleshu/math-conjectures, commit 4153430, 18 December 2026, a written proof, not in Lean (not checked by us). https://github.com/Caleshu/math-conjectures/commit/41534303ceab2b9314d0fe833681bcad10a8b367
- S. Brown, Presencis-com/formal-proofs, commit 80aac31, 24 December 2026, Lean proofs of both statements; Palomar entry PALOMAR-2026-12-25-000073. https://github.com/Presencis-com/formal-proofs/commit/80aac31302c2f0e7754e375ff041a4a537d0408e ; https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000073
- Formal Conjectures: pull request 9865 (adds the statement, merged 15 December 2026) and pull request 11865 (proposes to mark both statements as solved with the Palomar entry; open on 25 December 2026). https://github.com/google-deepmind/formal-conjectures/pull/9865 ; https://github.com/google-deepmind/formal-conjectures/pull/11865

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51730538135

Checked type:

```lean
∀ (k : Nat), instLENat.le 3 k → Exists fun n₀ => ∀ (n : Nat), GE.ge n n₀ → Arxiv.«2603.16004».IsPPosition n k Set.univ
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
