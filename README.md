# open-math-swarm

A large parallel AI effort on open mathematical problems, with every accepted proof checked in Lean 4.
The problems come from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), Google
DeepMind's database of formally stated open problems (Erdős problems, OEIS conjectures, the Kourovka
notebook, Ben Green's open problems and more), and from conjectures in recent arXiv papers.

**Final tally, December 25, 2026** (first round, finished). [Full list with sources](results/CANDIDATES.md).

177 conjectures and questions from arXiv papers got a Lean-checked proof or disproof. We then searched for earlier solutions of every one:
77 had been solved by others, 33 follow quickly from known results, 9 are partly or possibly solved, and for **58 we found no earlier
solution**. Most of those are short: we rate 1 as worth a paper, 35 as worth a short note and 22 as small.

- **A solid that breaks a 1989 conjecture.** M. Lassak conjectured that for every centrally symmetric convex solid M, every convex shape fits, after a
  suitable affine stretch, between M and the copy of M scaled three times from its center. [The solid with corners ±(1,0,0), ±(0,1,0), ±(0,0,1),
  ±(2,2,2)](https://github.com/AccelerateHumanity/open-math-swarm/tree/main/results/Lassak-1989) is a counterexample: a tetrahedron does not fit. Source: Problem 15 of arXiv:2611.21947.
- **Caching games.** One player hides d treasures in n boxes. The searcher names up to k boxes per turn and loses the first time none of them holds
  a treasure. We proved [Conjecture 1.5](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/p20/work/p20/2310_13777_Conjecture_1_5_implies_Conjecture_1_7) of Jánosik, Miklós, Simon and Zólomy (arXiv:2310.13777): the searcher's best winning chance is exactly
  k^d / C(n+d-1, d) whenever n ≥ d(k-1)+1. The formula, the upper bound and the cases d = 2, d = 3 and very large n were known before (Csóka, Pálvölgyi
  and the authors). Lean checks the value of the discrete game; the continuous half uses published inequalities and is not in Lean.
- **A Rubik's cube with infinitely many layers.** For the odd cube without edge and corner pieces and with countably many layers, we answered two open
  questions of J. E. Tisdell (arXiv:2502.01650). [Every pattern that passes the paper's colour count can be reached](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/p10/work/p10/2502_01650_Section_6_question_2) by turning, including two that the
  paper suggests as possibly unreachable. And [some scrambles need ω² turns](https://github.com/AccelerateHumanity/open-math-swarm/tree/cloud/p10/work/p10/2502_01650_Section_6_question_6), infinitely many infinite rounds, so the paper's upper bound cannot be improved.

No mathematician has reviewed these results, and "no earlier solution found" does not prove that we were first. If you know an
earlier source, please open an issue. The table further down is a separate list: 14 statements from Formal Conjectures, none of them
a first solution.

A second round was started and then stopped partway on December 25. Its raw results are on the branches `cloud/r01` to `cloud/r12`,
`cloud/s01` to `cloud/s10` and `cloud/t01`. They have not been searched for earlier solutions, several are already known to be solved by others,
and none is counted here.

## Targets

1. All 2,460 statements tagged `research open` in Formal Conjectures at commit
[`5f2098d`](https://github.com/google-deepmind/formal-conjectures/tree/5f2098d5aa4410777edbbc2d49b5b8671eec7835)
(1,477 problem files). Many of them have been settled since, mostly in the last few months.
2. Conjectures and open questions stated in recent arXiv papers that no tracker, issue or pull request
mentions yet. These are stated in Lean by us, and a separate reviewer compares the statement with the paper.

<!-- results:start -->
## Results

14 statements settled in Lean and reviewed so far: 1 × special case or variant, 10 × already solved elsewhere, 3 × flaw in a formal statement. Each entry has the proof, the checker's record, the argument in words and what our literature searches found.

| Result | Kind | Statement |
|---|---|---|
| [Erdős Problem 160: a further Lean proof of the known upper bound h(n) = O(n^(log 7/log 19))](results/Erdos160-erdos-160-better-upper/) | Special case or variant | [`Erdos160.erdos_160.better_upper`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/160.lean) |
| [Equation 677 does not imply Equation 255 in finite magmas (known order-377 counterexample)](results/EquationalTheories-677-255-Finite-Equation677-implies-Equation255/) | Already solved elsewhere | [`EquationalTheories_677_255.Finite.Equation677_implies_Equation255`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Other/EquationalTheories_677_255.lean) |
| [Minimum-surface integral boxes need not be unique: a Lean check of a published counterexample](results/Arxiv-2602-02349-minimum-surface-box-unique/) | Already solved elsewhere | [`Arxiv.«2602.02349».minimum_surface_box_unique`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean) |
| [OEIS A331631 is a permutation of the positive integers: a further Lean proof of a known result](results/OeisA331631-conjecture/) | Already solved elsewhere | [`OeisA331631.conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/OEIS/331631.lean) |
| [Prime gap tug of war (OEIS A092243): a positive score beyond n = 250000, known since 2004](results/OeisA92243-conjecture1/) | Already solved elsewhere | [`OeisA92243.conjecture1`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/OEIS/92243.lean) |
| [The Beck–Fiala conjecture with constant 66: a Lean proof of a known result](results/BeckFiala-beck-fiala-conjecture/) | Already solved elsewhere | [`BeckFiala.beck_fiala_conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Wikipedia/BeckFialaConjecture.lean) |
| [The second player wins the permutation avoidance game for every k ≥ 3 and large n (known result)](results/Arxiv-2603-16004-second-player-wins/) | Already solved elsewhere | [`Arxiv.«2603.16004».second_player_wins`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean) |
| [Tournaments without rainbow directed cycles need not have a monochromatic source: a further Lean proof of a known counterexample](results/SandsSauerWoodrow-sands-sauer-woodrow-variants-rainbow-cycle/) | Already solved elsewhere | [`SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Other/SandsSauerWoodrow.lean) |
| [Ulfarsson's Conjecture 2.9 on the permutation avoidance game: a further Lean proof of a known result](results/Arxiv-2603-16004-reverse-strategy-wins/) | Already solved elsewhere | [`Arxiv.«2603.16004».reverse_strategy_wins`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2603.16004/PermutationAvoidanceGame.lean) |
| [Visibly pushdown subsets of groups are recognisable: a further Lean proof of Conjecture 1 of Ciobanu and Turaev](results/Arxiv-2604-22375-isRegular-preimage-of-isVPL/) | Already solved elsewhere | [`Arxiv.«2604.22375».isRegular_preimage_of_isVPL`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean) |
| [Weak approximation by points in C_k(X) for Polish X: a further Lean proof](results/OpenProblemsInTopologyII-Chapter15-problem-361/) | Already solved elsewhere | [`OpenProblemsInTopologyII.Chapter15.problem_361`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter15.lean) |
| [Erdős Problem 354(ii): the formal statement asks only for some base, and the golden ratio works](results/Erdos354-erdos-354-parts-ii/) | Flaw in a formal statement | [`Erdos354.erdos_354.parts.ii`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/354.lean) |
| [No family is "totally MAD" under the definition as printed and formalized](results/OpenProblemsInTopologyII-Chapter19-problem-410/) | Flaw in a formal statement | [`OpenProblemsInTopologyII.Chapter19.problem_410`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter19.lean) |
| [Three-dimensional Lieb–Thirring conjecture: the formal statement is trivially true (analytic in place of smooth)](results/LiebThirring3DConjecture-lieb-thirring-3d-conjecture/) | Flaw in a formal statement | [`LiebThirring3DConjecture.lieb_thirring_3d_conjecture`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Paper/LiebThirring3DConjecture.lean) |
<!-- results:end -->

## How results are labeled

- **Lean-verified**: a Lean 4 proof accepted by this repository's checker (below) with only the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Refereed**: an informal argument that survived independent AI referees (correctness,
  faithfulness to the formal statement, literature). Not machine-checked.
- **Literature**: the problem is already solved in published work; the reference is given.
- **Formalization issue**: the Lean statement does not say what its source intends; reported with a
  demonstration.

## Has it been done before?

That question comes first for every problem, before any mathematics: many statements still tagged open
have been settled, sometimes only in a pull request or an issue. A result is called new only if two
separate literature searches, one by the problem's name and one by its mathematical content, both find
no earlier resolution. If someone was first, the entry says so and credits them.

## The checker

[`checker/`](checker/) compiles each candidate against the pinned Formal Conjectures workspace.
The statement being proved is never retyped by hand: the checker loads the compiled upstream
theorem, builds the expected type from it (or its negation, for a disproof), and asks the Lean
kernel to accept the candidate's `Swarm.solution` at exactly that type. It then lists every axiom
the result depends on, and finally replays every declaration of the candidate through the kernel a
second time with `leanchecker`. Constructs that could bypass the kernel (`sorry`, new axioms,
`debug.skipKernelTC`, `unsafe`, metaprogramming commands) are rejected before compilation. [`checker/tests/`](checker/tests/) holds
three good proofs and six bad ones, including a forged declaration, that the checker must tell apart.

## How this was made

Many Claude agents (Anthropic) work in parallel: one per problem file for a first pass, more on the
promising ones and on the prize problems, then Lean formalization and separate reviewers for every
claim. [`cloud/`](cloud/) holds the scripts and prompts. The write-ups and proofs are AI-generated.
Corrections and reports of errors are welcome as issues.
