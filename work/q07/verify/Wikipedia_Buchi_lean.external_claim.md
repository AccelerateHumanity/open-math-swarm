# External claim check: Buchi.buchi_problem and Buchi.buchi_problem_M5 (2026-12-25)

## Verdicts
- `Buchi.buchi_problem`: **solved_in_literature**. Two public Lean proofs exist.
- `Buchi.buchi_problem_M5` (`IsBuchi 5`): **claim_unverified**. PR 11127 and both Lean proofs do not touch it.

Nothing was compiled or kernel-checked here. The verdict on `buchi_problem` rests on reading source text and on the verification records published by others.

## The claim
PR 11127 (commit 9f723e7b7, Baris Ari, 2026-12-22, open) retags only `buchi_problem`, citing Smith, PALOMAR-2026-12-19-000026. The registry page is blocked here and was NOT opened. The registry's acceptance is known only from the PR and from a search extract of MathWorld.

## Proof 1: Evan Sinclair Smith (with OpenAI Codex)
https://github.com/evnsnclr/buchi-palomar, commit 32287af3914d1b86cea20df814524c116d8d915a
(local: /root/lab/repos/evnsnclr--buchi-palomar). `Solution.lean`, 708 lines, read in full.

- Statement: `IsBuchi` and `buchi_problem : ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M` are the same text as the target. No extra hypotheses.
- `Solution` does not import `Challenge` (the only file with `sorry`). Its import closure is 647 project modules, none missing; everything else is Mathlib, Batteries or Lean.
- Text scan of all Lean files: no `axiom` declaration, `sorry`, `native_decide`, `sorryAx`, `skipKernelTC`, `addDecl` or environment edit. One `opaque` has a real body. A few custom tactics exist; they only build terms.
- Toolchain is Lean 4.35.0, so use inside Formal Conjectures would need a port.

Argument, checked by reading:
1. Put b = 2x, c = x^2 + a and take the 27 forms c + ib + i^2. The deep input `uniformFormsBound` (OpenAI, repository openai/math, vendored) gives, off one fixed homogeneous P = 0, sum of local losses <= 4h + rad + C (coefficient 3 + 100*9*29/26100 = 4).
2. At each place at most two of the 27 losses are large, and square values make each radical step cost double. This gives 27h + 4 rad <= 4(4h + rad + C) + D, so 11h is bounded and b is bounded.
3. The finitely many b and the zero coordinates are absorbed into P, so all bad 27-blocks lie on one curve.
4. A block of length 2 deg P + 27 forces P to vanish along a whole parabola, so a is a root of a fixed nonzero polynomial: finitely many a.
5. For each a != 0, a = (y-x)(y+x) bounds x. Finitely many bad pairs, then a shift count, finishes.

Steps 2 to 5 are elementary and I found no gap. Step 1 is a very deep theorem (of abc/Vojta strength). I read its statement (`UniformFormsBound`) and its three-line final assembly, not its proof of several hundred files. It is a proved theorem in the source, not a hypothesis.

## Proof 2: Alpöge, an anonymous collaborator and Claude; edition by Andrew V. Sutherland
https://github.com/AndrewVSutherland/alpoge-anon-claude, commit d4095ece07abc1a29b3b774a14932f72dc158b13
(local: /root/lab/repos/sutherland--alpoge-anon-claude).

- `buchi_integerSquares` (project 05) proves Büchi's problem over ℤ with an explicit, tower-type length.
- `further/formal-conjectures/BuchiBridge.lean`, read, derives the exact Formal Conjectures statement from it. The hypothesis of the bridge is the standalone `BuchiProblem.Statement`, proved in `further/bridges/BuchiProblemProved.lean`.
- Read in the repository: the bridge log lists only propext, Classical.choice, Quot.sound; `VERIFICATION.md` records that `BuchiProblem` passed eight checks, including nanoda, con-ron, con-leche and Lean's kernel. These are the repository's reports, not reproduced here.
- The internal proof was not read. A text scan of project 05 for axiom/unsafe declarations, sorry, native_decide, sorryAx and skipKernelTC printed no hit, but it ran under a time limit and its completion was not confirmed.

## buchi_problem_M5
Neither proof gives M = 5 (Smith's README says so; the other length is a tower). The only claim found is S. Y. Xiao, arXiv:2412.16740v3, Theorem 1.3, which states exactly the five-square case. I read only its opening pages and did not referee the proof. No sign of publication was found: the search extracts call it awaiting peer review (July 2025) and "announced" (May 2026).

## Not opened or not done
- Palomar entry, MathWorld, ProofXiv and Wikipedia pages (extracts only).
- Smith's PROOF.md, Jack Ryan's paper, and the upstream openai/math repository (vendored copy only; its stated eight compatibility edits were not compared).
- lefttosolve2/open-math-agents PR 285866, listed as containing a verified `Buchi.buchi_problem` file.
- GitHub searches and the PR 11127 discussion (rate limit or no access).

## Recommendation
Stop work on `buchi_problem` as an open problem. Keep `buchi_problem_M5` open with Xiao's preprint noted.
