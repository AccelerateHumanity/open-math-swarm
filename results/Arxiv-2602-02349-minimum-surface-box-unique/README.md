# Minimum-surface integral boxes need not be unique: a Lean check of a published counterexample

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `Arxiv.«2602.02349».minimum_surface_box_unique` in [`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean) (tagged `research open` at commit `5f2098d`). It is disproved here in Lean.

## What was shown

Rotgé and Tenenbaum ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349), after equation (1.1)) leave open whether, for each volume $n$ and dimension $k$, the box with positive integer edges, product $n$ and least surface is unique once its edges are sorted; it is unique for $k=2$, and they report numerical confirmation for $k\in\{3,4,5\}$ and $n\le10^8$. The formal statement asserts uniqueness for all $n\ge1$ and $k\ge2$ and matches this question: its objective $\sum_i\prod_{j\ne i}d_j=n\sum_i 1/d_i$ is half the surface, and the bound $d_i\le n$ built into the type excludes no box. The accepted theorem is the negation, and it uses no quirk of the formalization: in dimension 3, at $n=136541609120$, the distinct boxes $3838\times5656\times6290$ and $4040\times4921\times6868$ both have half-surface $81424988$, and no box of that volume has less. The answer was already known: the earliest public disproof we found is [pull request #8687](https://github.com/google-deepmind/formal-conjectures/pull/8687) by GitHub user wiseguy325 (29 November 2026, 17:24 UTC), with a product of nine primes, and [Robert Smith](https://github.com/robertbsmith/integral-box-uniqueness) published the much smaller volume $3232819590$ the same day (18:10 UTC), both with Lean proofs; a separate enumeration of all boxes confirms both examples. The counterexample used here is not new either: the volume and the two boxes were taken from [MathWorld](https://mathworld.wolfram.com/Minimum-SurfaceIntegralBox.html), which reports an example that [Tyler B. Hughes](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000036) had already verified in Lean (December 2026), and only our Lean check of minimality was written separately. The theorem concerns dimension 3 only; [Yi Yu](https://doi.org/10.5281/zenodo.24889582) (6 December 2026) proved that uniqueness fails in every dimension $k\ge3$ for infinitely many volumes.

## The argument in words

The counterexample is the one published by Tyler B. Hughes, as reported on MathWorld. The argument below is the one checked in our Lean file.

**Setup.** Let $n=136541609120=2^5\cdot5\cdot7\cdot17\cdot19\cdot37\cdot101^2$ and $H=81424988$. A box with edges $a\le b\le c$ and $abc=n$ has half-surface $h=bc+a(b+c)$, and $bc=n/a$.

**The two boxes.** We have $3838=2\cdot19\cdot101$, $5656=2^3\cdot7\cdot101$, $6290=2\cdot5\cdot17\cdot37$, and $4040=2^3\cdot5\cdot101$, $4921=7\cdot19\cdot37$, $6868=2^2\cdot17\cdot101$, so both triples have product $n$. Their half-surfaces are $21707728+24141020+35576240=H$ and $19880840+27746720+33797428=H$.

**Lower bound.** Let $a\le b\le c$ be positive integers with $abc=n$. Then $a\mid n$, and $a\le5149$ because $5150^3>n$. For every divisor $a$ of $n$ in this range, at least one of the following holds, and each one gives $h\ge H$.

1. $n/a\ge H$. Then $h\ge bc=n/a\ge H$.
2. $n/a<H$ and $(H-n/a)^2\le4an$. Since $(b+c)^2\ge4bc$, we get $(a(b+c))^2\ge4a^2bc=4an\ge(H-n/a)^2$, so $a(b+c)\ge H-n/a$ and $h\ge H$.
3. $n/a<6000^2$, and $ab+a\cdot\frac{n/a}{b}+\frac{n}{a}\ge H$ for every divisor $b$ of $n/a$ with $a\le b<6000$. Here $b^2\le bc=n/a$ forces $b<6000$, so the middle edge of the box is among the values tested.

That one of these cases applies to each divisor $a\le5149$ is a finite computation, evaluated by the Lean kernel.

**Conclusion.** Both boxes attain the minimum $H$, and they are different sorted triples. So for this $n$ and $k=3$ the minimizer is not unique, and the statement for all $n\ge1$, $k\ge2$ is false.

**Checking the computation by hand** (not part of the Lean file). The quantity $n/a+2\sqrt{an}$ bounds $h$ from below and is decreasing for $a\le n^{1/3}$. At $a=3808$ we have $(H-n/3808)^2=45568473^2=2076485731551729<2079801790115840=4\cdot3808\,n$, so every $a\le3808$ gives $h>H$. The divisors of $n$ from $3809$ to $5149$ are $3838, 4040, 4144, 4256, 4403, 4522, 4760, 4921, 5032$. For these, $b\le\sqrt{n/a}<5965$, so $b$ is one of these nine numbers or one of $5168, 5180, 5320, 5624, 5656, 5920$. Requiring $b\mid n/a$ and $a\le b\le\sqrt{n/a}$ leaves ten boxes:

- $a=3838$: $b=4040, 4144, 4403, 4760, 5032, 5180, 5656$, with half-surfaces $84879188, 84430142, 83485994, 82530332, 82023716, 81816464, 81424988$.
- $a=4040$: $b=4403, 4522, 4921$, with half-surfaces $82596588, 82261268, 81424988$.

Hence the two boxes above are the only minimizers for this $n$, as Hughes also proved in Lean. Our theorem asserts only that there are at least two.

## Has it been done before?

Yes. See the references.

- J. Rotgé and G. Tenenbaum, On integral boxes of minimal surface, arXiv:2602.02349 (2 February 2026), question after equation (1.1); J. Number Theory 289 (2026), 85–95. https://arxiv.org/abs/2602.02349
- Formal statement: Formal Conjectures, FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean. https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean
- wiseguy325 (GitHub), pull request #8687 to Formal Conjectures, opened 29 November 2026, 17:24 UTC: Lean disproof with n = 351643186705871067273690732127. The earliest public disproof we found. https://github.com/google-deepmind/formal-conjectures/pull/8687
- Robert Smith, Minimum-surface integral boxes are not always unique, GitHub repository (first commit 29 November 2026, 18:10 UTC) and Palomar entry PALOMAR-2026-11-29-000138: Lean disproof with n = 3232819590, which Smith reports from a computer search to be the smallest such volume in dimension 3. https://github.com/robertbsmith/integral-box-uniqueness and https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000138
- Yi Yu, Integral boxes of minimal surface are non-unique in every dimension k ≥ 3, for infinitely many volumes, Zenodo, 6 December 2026. https://doi.org/10.5281/zenodo.24889582
- Julian Mostbauer, integral-box-uniqueness-4d, GitHub, 7 December 2026: reports the smallest counterexample in dimension 4 and Lean proofs of non-uniqueness for every k ≥ 3. https://github.com/Julian-Mostbauer/integral-box-uniqueness-4d
- Josh Roberts, Zenodo deposit, 9 December 2026: reports a Lean disproof with n = 218877193308559788381. https://doi.org/10.5281/zenodo.25026287
- Andreas Bernhard, Infinitely Many Squarefree Volumes with Nonunique Minimum-Surface Integral Boxes, certXiv:2612.00057, 9 December 2026. https://certxiv.org/abs/certxiv:2612.00057
- Tyler B. Hughes, Independent Lean 4 Disproof of Uniqueness of Minimum-Surface Integral Boxes, GitHub repository (10 December 2026) and Palomar entry PALOMAR-2026-12-12-000036: origin of the volume and boxes used here, with a Lean proof that they are the only two minimizers. https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000036 and https://github.com/mathdiscoveries/integral-box-uniqueness-refutation
- E. W. Weisstein, Minimum-Surface Integral Box, MathWorld: where the volume and boxes used here were read. https://mathworld.wolfram.com/Minimum-SurfaceIntegralBox.html
- AItoBit (GitHub), pull request #11012 to Formal Conjectures, 21 December 2026: short Lean proof for Smith's volume. https://github.com/google-deepmind/formal-conjectures/pull/11012
- patators-commits (GitHub), pull request #11359 to Formal Conjectures, 22 December 2026: Lean proof of non-uniqueness for every dimension k ≥ 3. https://github.com/google-deepmind/formal-conjectures/pull/11359

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51728517075

Checked type:

```lean
Not
  (∀ (n : Nat),
    instLENat.le 1 n → ∀ (k : Nat), instLENat.le 2 k → ExistsUnique fun d => Arxiv.«2602.02349».IsMinimizer d)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
