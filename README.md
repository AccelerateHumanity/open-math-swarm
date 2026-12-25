# open-math-swarm

A large parallel AI effort on open problems from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures), Google DeepMind's
Lean 4 database of open mathematical problems (Erdős problems, OEIS conjectures, the Kourovka
notebook, Ben Green's open problems, problems from papers and Wikipedia lists, and more).

**Status: in progress, started December 24, 2026.** Results appear in [`results/`](results/) only
after they pass the checks below. Nothing here is peer reviewed.

## Target

All 2,460 statements tagged `research open` in Formal Conjectures at commit
[`5f2098d`](https://github.com/google-deepmind/formal-conjectures/tree/5f2098d5aa4410777edbbc2d49b5b8671eec7835)
(1,477 problem files).

## How results are labeled

- **Lean-verified**: a Lean 4 proof accepted by this repository's checker (below) with only the
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Refereed**: an informal argument that survived three independent adversarial referees
  (correctness, faithfulness to the formal statement, literature). Not machine-checked.
- **Literature**: the problem is already solved in published work; the reference is given.
- **Formalization issue**: the Lean statement does not say what its source intends; reported with a
  demonstration.

## The checker

[`checker/`](checker/) compiles each candidate against the pinned Formal Conjectures workspace.
The statement being proved is never retyped by hand: the checker loads the compiled upstream
theorem, builds the expected type from it (or its negation, for a disproof), and asks the Lean
kernel to accept the candidate's `Swarm.solution` at exactly that type. It then lists every axiom
the result depends on. Constructs that could bypass the kernel (`sorry`, new axioms,
`debug.skipKernelTC`, `unsafe`, metaprogramming commands) are rejected before compilation.

## How this was made

The problems are attacked by many Claude agents (Anthropic) working in parallel: a triage pass
over every open statement, deeper attacks on tractable ones, adversarial refereeing of every claim,
and Lean formalization. The write-ups and proofs are AI-generated. Corrections and reports of
errors are welcome as issues.
