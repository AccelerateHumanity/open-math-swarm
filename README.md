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
one good proof and five bad ones, including a forged declaration, that the checker must tell apart.

## How this was made

Many Claude agents (Anthropic) work in parallel: one per problem file for a first pass, more on the
promising ones and on the prize problems, then Lean formalization and separate reviewers for every
claim. [`cloud/`](cloud/) holds the scripts and prompts. The write-ups and proofs are AI-generated.
Corrections and reports of errors are welcome as issues.
