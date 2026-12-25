# Tournaments without rainbow directed cycles need not have a monochromatic source: a further Lean proof of a known counterexample

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `SandsSauerWoodrow.sands_sauer_woodrow.variants.rainbow_cycle` in [`FormalConjectures/Other/SandsSauerWoodrow.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Other/SandsSauerWoodrow.lean) (tagged `research open` at commit `5f2098d`). It is disproved here in Lean.

## What was shown

The second problem on the Open Problem Garden page [Monochromatic reachability or rainbow triangles](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles) (posted by M. DeVos in 2008) asks whether every finite tournament with coloured arcs, with any number of colours, has either a rainbow directed cycle, that is, one whose arcs all have different colours, or a vertex from which every other vertex can be reached by a monochromatic directed path. The formal statement says exactly this, with cycles of every length at least 3 covered, and the accepted theorem is its negation, proved by an explicit example that uses no edge case of the definitions: a tournament on the vertices $0,\dots,5$ with four colours that has no rainbow directed cycle and in which no vertex $v$ reaches $v-1$ (mod 6). The answer was already public: J. A. Ponce Cerón's repository [ssw-rainbow-cycle-lean](https://github.com/jose-ponce-1/ssw-rainbow-cycle-lean), created on 24 December 2026 at 15:47 UTC, about twelve and a half hours before our proof was checked, disproves the same formal statement in Lean with the same coloured tournament up to renaming vertices and colours. This is the earliest answer that we found; it is not refereed, and we read it and checked its example with our own script but did not recompile it. The coloured tournament itself had appeared before, in work on the version that forbids only rainbow triangles, in the repositories [vibemathing/problem-opg-1808-monochromatic-reachability](https://github.com/vibemathing/problem-opg-1808-monochromatic-reachability/pull/8) (6 September 2026) and [ssw-four-colours-lean](https://github.com/kbuehler17/ssw-four-colours-lean) by K. Buehler (20 December 2026), where we found no remark on longer rainbow cycles. It differs in the colour of one arc from the 2004 example of Galeana-Sánchez and Rojas-Monroy as recorded in Formal Conjectures, which has a rainbow directed 4-cycle and therefore does not answer the question. Our example came from a separate computer search, but later, so this entry is a further machine-checked proof of a known answer and makes no claim of priority. The original three-colour problem of Sands, Sauer and Woodrow, which forbids only rainbow directed triangles, is not affected and is still listed as open.

## The argument in words

**Statement proved.** There is a tournament on six vertices, with arcs in four colours, such that

1. it has no rainbow directed cycle of any length (rainbow: all arcs have different colours), and
2. no vertex reaches all the others by monochromatic directed paths (the colour of the path may depend on its end vertex).

So the answer to the question is no.

**The tournament.** The vertices are $0,1,\dots,5$, read modulo 6. The colours are A, B, C, D (0, 1, 2, 3 in the Lean file). The arcs are:

- A: 0→1, 1→3, 3→4
- B: 4→1, 1→2, 2→5, 4→5, 3→0
- C: 5→0, 0→2, 2→3
- D: 2→4, 4→0, 3→5, 5→1

These are the twelve arcs $v\to v+1$ and $v\to v+2$, together with 2→5, 3→0 and 4→1. Two different residues modulo 6 differ by ±1, ±2 or 3, so each pair of vertices is joined by exactly one arc, and this is a tournament.

**Step 1: there is no rainbow directed cycle.** With four colours, a rainbow cycle has at most four arcs. A tournament has no directed cycle of length 1 or 2. So only lengths 3 and 4 remain.

*Length 3.* The out-degrees of $0,\dots,5$ are 2, 2, 3, 3, 3, 2. Three vertices that do not form a directed triangle contain exactly one vertex with arcs to the other two. Hence the number of directed triangles is $\binom{6}{3}-(1+1+3+3+3+1)=8$. Here they are with the colours of their arcs in order; each repeats a colour.

| triangle | colours |
|---|---|
| 0→1→3→0 | A, A, B |
| 0→2→3→0 | C, C, B |
| 0→2→4→0 | C, D, D |
| 0→2→5→0 | C, B, C |
| 1→2→4→1 | B, D, B |
| 1→2→5→1 | B, B, D |
| 1→3→4→1 | A, A, B |
| 1→3→5→1 | A, D, D |

*Length 4.* A rainbow directed 4-cycle would contain each colour exactly once, so exactly one A-arc and exactly one C-arc. These two arcs are either consecutive or opposite.

Consecutive: A-arcs end in 1, 3, 4 and C-arcs start in 5, 0, 2, so a C-arc never follows an A-arc. C-arcs end in 0, 2, 3 and A-arcs start in 0, 1, 3, so an A-arc follows a C-arc only in 5→0→1 and in 2→3→4.

- To close 5→0→1 we need 1→x→5. The vertex 1 has arcs only to 2 and 3. For x = 3 the arc 1→3 is a second A-arc. For x = 2 the arcs 1→2 and 2→5 are both B.
- To close 2→3→4 we need 4→x→2. The vertex 2 receives arcs only from 0 and 1. For x = 0 the arc 0→2 is a second C-arc. For x = 1 the arcs 4→1 and 1→2 are both B.

Opposite: the two arcs have no common vertex, and they determine the cycle. There are five such pairs.

- 0→1 and 2→3: the cycle 0→1→2→3→0 has colours A, B, C, B.
- 1→3 and 5→0: the cycle 1→3→5→0→1 has colours A, D, C, A.
- 3→4 and 0→2: the cycle 3→4→0→2→3 has colours A, D, C, C.
- 1→3 and 0→2: the cycle would need the arc 2→1, but the arc is 1→2.
- 3→4 and 5→0: the cycle would need the arc 0→3, but the arc is 3→0.

So no directed 4-cycle is rainbow, and Step 1 is complete.

**Step 2: vertex $v$ never reaches $v-1$.** The colour classes are small. A is the path 0→1→3→4. B is the path 4→1→2→5 together with 4→5 and 3→0. C is the path 5→0→2→3. D consists of the paths 2→4→0 and 3→5→1. The table lists the vertices that can be reached from $v$ by following arcs of a single colour.

| $v$ | A | B | C | D | not reached |
|---|---|---|---|---|---|
| 0 | 1, 3, 4 | – | 2, 3 | – | 5 |
| 1 | 3, 4 | 2, 5 | – | – | 0 |
| 2 | – | 5 | 3 | 0, 4 | 1 |
| 3 | 4 | 0 | – | 1, 5 | 2 |
| 4 | – | 1, 2, 5 | – | 0 | 3 |
| 5 | – | – | 0, 2, 3 | 1 | 4 |

Each listed set, together with $v$, is closed under following arcs of its colour, so by induction along a path nothing else can be reached in that colour. No row contains $v-1$, so no vertex reaches all the others. This proves the statement.

**In the Lean file** the hand lists are replaced by exhaustive evaluation in the kernel: all triples and quadruples of vertices in Step 1, and the 24 sets of the table in Step 2. The only general steps are the counting argument that a rainbow cycle has at most four arcs and the induction along a path.

**Remarks (not part of the Lean file).**

1. With three colours, a rainbow directed cycle in a tournament has length exactly 3, so the question is then the original Sands–Sauer–Woodrow problem. The example uses four colours and says nothing about that case.
2. If the arc 3→0 is given colour D instead of B, the result is, up to renaming, the four-colour example of Galeana-Sánchez and Rojas-Monroy as recorded in Formal Conjectures. There the cycle 0→1→2→3→0 has the colours A, B, C, D, so it is rainbow.
3. No vertex is reached from all the others either, because $v-1$ is not reached from $v$. So the same tournament also gives a negative answer, for $k=4$, to Question 1.2 of Aikin and Bland (2019): must a tournament with arcs in $k$ colours, without rainbow triangles and without rainbow cycles of length $k$, have a vertex that every other vertex reaches by a monochromatic path?
4. Adding vertices that only receive arcs from the earlier vertices, with arbitrary colours, gives examples on every larger number of vertices and with more colours. An exhaustive computer search found no example on five or fewer vertices, for any number of colours.

## Has it been done before?

Yes. See the references.

- J. A. Ponce Cerón, Refutation of DeVos's Rainbow Directed Cycle Question in Lean 4, GitHub repository created 24 December 2026, 15:47 UTC (not refereed; AI-assisted according to its own disclosure). The earliest answer we found: same formal statement, same coloured tournament up to renaming. https://github.com/jose-ponce-1/ssw-rainbow-cycle-lean
- Open Problem Garden, Monochromatic reachability or rainbow triangles, posted by M. DeVos, 15 July 2008; the question is the second problem on the page. https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
- D. B. West, Monosources vs. Rainbow Cycles, REGS 2011 problem page; the same question is Problem 2. https://dwest.web.illinois.edu/regs/msourcyc.html
- B. Kinnersley and E. Yeager, in D. B. West's page Results: Combinatorics REGS 2011. Earlier partial negative results, stated without proof: one cannot guarantee a monochromatic source or a rainbow cycle of length exactly equal to the number of colours, and the version with unspecified length fails if one arc is left uncoloured. https://dwest.web.illinois.edu/regs/11results.html
- K. Buehler, ssw-four-colours-lean, GitHub, 20 December 2026, and Palomar entry PALOMAR-2026-12-21-000079. Lists this colouring as the second of two classes found by exhaustive search for the version that forbids only rainbow triangles. https://github.com/kbuehler17/ssw-four-colours-lean
- vibemathing, problem-opg-1808-monochromatic-reachability, pull request 8, merged 6 September 2026. Contains the same coloured tournament up to renaming, as a control example for the version that forbids only rainbow triangles. https://github.com/vibemathing/problem-opg-1808-monochromatic-reachability/pull/8
- H. Galeana-Sánchez and R. Rojas-Monroy, A counterexample to a conjecture on edge-coloured tournaments, Discrete Math. 282 (2004), 275–276 (not read directly; compared through the version recorded in Formal Conjectures). https://doi.org/10.1016/j.disc.2003.11.015
- J. Aikin and A. Bland, Monochromatic sinks in 3-switched tournaments, Australas. J. Combin. 73(1) (2019), 71–83. States the related Question 1.2 as open and notes that the earlier examples with five and four colours contain rainbow cycles of length five and four. https://ajc.maths.uq.edu.au/pdf/73/ajc_v73_p071.pdf
- B. Sands, N. Sauer and R. Woodrow, On monochromatic paths in edge-coloured digraphs, J. Combin. Theory Ser. B 33 (1982), 271–275; source of the original three-colour problem. https://doi.org/10.1016/0095-8956(82)90047-8
- The formal statement, Formal Conjectures pull request #10659 (merged 19 December 2026); still tagged as open there on 25 December 2026. https://github.com/google-deepmind/formal-conjectures/pull/10659

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51723365464

Checked type:

```lean
Not
  (∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C),
    G.IsTournament →
      Not
          (Exists fun n =>
            Exists fun p =>
              And (Function.Injective p)
                (And (∀ (i : Fin (instHAdd.hAdd n 3)), G.Adj (p i) (p (instHAdd.hAdd i 1)))
                  (Function.Injective fun i => c (p i) (p (instHAdd.hAdd i 1))))) →
        Exists fun v => ∀ (w : V), SandsSauerWoodrow.MonoReachable G c v w)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
