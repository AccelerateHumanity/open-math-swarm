# Erdős Problem 160: a further Lean proof of the known upper bound h(n) = O(n^(log 7/log 19))

**Special case or variant.** A result on a special case or variant, not the full problem.

Statement: `Erdos160.erdos_160.better_upper` in [`FormalConjectures/ErdosProblems/160.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/160.lean) (tagged `research open` at commit `5f2098d`). It is answered here in Lean.

## What was shown

Let $h(n)$ be the least number of colours needed to colour the integers $1,\dots,n$ so that every nonconstant four-term arithmetic progression receives at least three colours. [Erdős Problem 160](https://www.erdosproblems.com/160) asks for an estimate of $h(n)$ and is still listed as open; the formal statement proved here asks for less, namely an explicit function $f$ with $h(n)=O(f(n))$ and $f(n)=o(n^{2/3})$, where $2/3$ was the exponent on record when the statement was written in August 2025. The Lean definition of $h$ is the intended one (the progression must have exactly four elements, and giving every integer its own colour shows that the minimum exists), no quirk of it is used, and what is proved is $h(n)\le 7n^{\log 7/\log 19}$ for all $n\ge 1$, so $f(n)=n^{\log 7/\log 19}$ works, with $\log 7/\log 19=0.66087\ldots<2/3$. This was already known, with better exponents. Zach Hunter gave $h(N)\le N^{\log 3/\log 22+o(1)}$ (exponent about $0.355$) in a [forum comment](https://www.erdosproblems.com/forum/thread/160) of 18 October 2025, by combining a three-colouring of $\mathbb Z/22$ found by [Deng, Tidor and Zhao](https://arxiv.org/abs/2307.06914) with Behrend-type product colourings; later came $N^{1/3+o(1)}$ by [Itabe](https://github.com/ritabe-dev/ErdosProblem160-OneThirdUpper) (July 2026, preprint with a Lean proof), $N^{1/4+o(1)}$ by [Shi and Dong](https://arxiv.org/abs/2607.20752) (July 2026, preprint) and $\exp(C(\log N)^{3/4}(\log\log N)^{1/4})$ by [Pokulevskii](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000083&version=1) (December 2026, Lean proof). The exact formal statement had also been proved in Lean before, in the open-math-agents repository by the GitHub users TheWaler ([pull request 8017](https://github.com/lefttosolve2/open-math-agents/pull/8017), merged 27 November 2026, exponent $3/5$ from nine colours modulo 41) and pankajarm ([pull request 123793](https://github.com/lefttosolve2/open-math-agents/pull/123793), opened 29 November 2026, exponent $41/62$ from seven colours modulo 19), and by Mira Leung ([Formal Conjectures pull request 9325](https://github.com/google-deepmind/formal-conjectures/pull/9325), opened 6 December 2026, and [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000007&version=1)). Leung obtains the same bound $7n^{\log 7/\log 19}$ by the same digit argument; only the seven-colouring of $\mathbb Z/19$ is different. So this is a further machine-checked proof of a known partial result, weaker than the best known bounds; it does not settle Problem 160 and adds nothing new to it, and the upstream tag `research open` is out of date, as [issue 6694](https://github.com/google-deepmind/formal-conjectures/issues/6694) already says.

## The argument in words

**1. A colouring modulo 19.** Give the residues $0,1,\dots,18$ the colours $0,0,1,2,0,0,3,1,1,2,4,2,5,3,5,6,3,4,6$, and write $c$ for this map. The seven colour classes are {0,1,4,5}, {2,7,8}, {3,9,11}, {6,13,16}, {10,17}, {12,14} and {15,18}. No union of two classes contains a nonconstant four-term progression modulo 19. In other words, for every $a$ and every $d$ not divisible by 19, the residues $a, a+d, a+2d, a+3d$ receive at least three colours. This is a finite check of $19\cdot 18=342$ progressions, which the Lean kernel carries out by evaluation.

**2. Passing to digits.** Write a natural number $x$ in base 19 with digits $x_0,x_1,x_2,\dots$ (lowest first) and put $C_t(x)=\sum_{i<t}7^i c(x_i)$. This is a number below $7^t$ that records the colours of the lowest $t$ digits.

Claim: if $d\ge 1$ and $a+3d<19^t$, then $C_t$ takes at least three values on $a,a+d,a+2d,a+3d$.

The proof is by induction on $t$. For $t=0$ there is no such progression. Now let $a+3d<19^{t+1}$.

- If 19 does not divide $d$, the lowest digits of the four terms form a nonconstant progression modulo 19. By step 1 they have at least three colours. The colour of the lowest digit of $x$ is $C_{t+1}(x)$ modulo 7, so $C_{t+1}$ also takes at least three values.
- If $d=19e$, then $\lfloor (a+jd)/19\rfloor=\lfloor a/19\rfloor+je$ for $j=0,1,2,3$. These four numbers form a progression with step $e\ge 1$ below $19^t$. Moreover $\lfloor C_{t+1}(x)/7\rfloor=C_t(\lfloor x/19\rfloor)$. By the induction hypothesis these quotients take at least three values, hence so does $C_{t+1}$.

**3. The bound.** Suppose $n<19^t$ and colour each $x$ with $1\le x\le n$ by $C_t(x)$. Every nonconstant four-term progression inside $1,\dots,n$ satisfies the hypothesis of the claim, so $h(n)\le 7^t$. For $n\ge 1$ let $m=\lfloor\log_{19}n\rfloor$, take $t=m+1$, and put $\alpha=\log 7/\log 19$. Then $7^m=(19^m)^{\alpha}\le n^{\alpha}$, so $h(n)\le 7\cdot 7^m\le 7n^{\alpha}$.

**4. Comparison with $n^{2/3}$.** Since $7^3=343<361=19^2$, we have $\alpha<2/3$. Hence $n^{\alpha}/n^{2/3}=n^{-(2/3-\alpha)}\to 0$, which is the second half of the statement.

## Has it been done before?

Yes. See the references.

- Erdős Problem 160 (asks to estimate h(N); listed as open): https://www.erdosproblems.com/160
- leechlattice, MathOverflow answer, the bound h(n) = O(n^(2/3)) that the formal statement asks to improve (as cited in the Formal Conjectures file): https://mathoverflow.net/a/410815
- Z. Hunter, comment on Erdős Problem 160, Erdős Problems forum, 18 October 2025, as cited by Shi and Dong; the first bound with exponent below 2/3 that we found, h(N) ≤ N^(log 3/log 22 + o(1)): https://www.erdosproblems.com/forum/thread/160
- M. Deng, J. Tidor, Y. Zhao, Uniform sets with few progressions via colourings, Math. Proc. Cambridge Philos. Soc. 179 (2025), 79–103 (the three-colouring of Z/22 and the digit-product lemma): https://arxiv.org/abs/2307.06914
- R. Itabe, A candidate one-third upper bound for Erdős problem 160, unreviewed preprint with a Lean 4 formalization, 14 July 2026: https://github.com/ritabe-dev/ErdosProblem160-OneThirdUpper
- R. Shi, Y. Dong, An improved upper bound for colorings without symmetrically colored k-term arithmetic progressions, 22 July 2026, Corollary 1.3, h(N) ≤ N^(1/4 + o(1)): https://arxiv.org/abs/2607.20752
- TheWaler (GitHub), open-math-agents pull request 8017, merged 27 November 2026; the earliest Lean proof of this exact formal statement that we found, h(n) = O(n^(3/5)): https://github.com/lefttosolve2/open-math-agents/pull/8017
- pankajarm (GitHub), open-math-agents pull request 123793, opened 29 November 2026 and merged 2 December 2026; seven colours modulo 19, h(n) = O(n^(41/62)): https://github.com/lefttosolve2/open-math-agents/pull/123793
- M. Leung, Lean proof with the same exponent log 7/log 19, Formal Conjectures pull request 9325, opened 6 December 2026: https://github.com/google-deepmind/formal-conjectures/pull/9325
- M. Leung, Palomar entry PALOMAR-2026-12-10-000007 for the same proof: https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000007&version=1
- Solved conjectures project (curated by OpenAI Codex and Cinna Davis), Ruzsa's question on progressions in uniform sets, 13 December 2026; gives a subpolynomial upper bound for h(N): https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/
- D. Pokulevskii, An upper bound for Erdős problem 160, Palomar entry PALOMAR-2026-12-18-000083, h(N) ≤ exp(C (log N)^(3/4) (log log N)^(1/4)) for large N: https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000083&version=1
- Formal Conjectures issue 6694 (asks to mark this statement as solved): https://github.com/google-deepmind/formal-conjectures/issues/6694
- Formal Conjectures pull request 8284 (proposes to record the better bounds and to replace the comparison with n^(2/3) by a current one): https://github.com/google-deepmind/formal-conjectures/pull/8284

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51728132243

Checked type:

```lean
And (Asymptotics.IsBigO Filter.atTop (fun n => (Erdos160.erdos_160.h n).cast) Swarm.answer)
  (Asymptotics.IsLittleO Filter.atTop Swarm.answer fun n => instHPow.hPow n.cast (2 / 3))
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
