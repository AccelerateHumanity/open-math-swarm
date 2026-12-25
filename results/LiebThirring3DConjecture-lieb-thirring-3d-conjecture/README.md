# Three-dimensional Lieb–Thirring conjecture: the formal statement is trivially true (analytic in place of smooth)

**Flaw in a formal statement.** The formal statement does not say what its source means. The Lean proof shows the flaw; the real problem is not settled by it.

Statement: `LiebThirring3DConjecture.lieb_thirring_3d_conjecture` in [`FormalConjectures/Paper/LiebThirring3DConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Paper/LiebThirring3DConjecture.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

The formal statement asserts $K\int\rho^{5/3}\,dx\le T(\psi)$, with $K=\frac35(6\pi^2)^{2/3}$, for every finite $L^2$-orthonormal family of compactly supported functions $\psi_j:\mathbb{R}^3\to\mathbb{C}$ satisfying `ContDiff ℝ ⊤`. In the Mathlib version used, the exponent `⊤` means real-analytic; infinitely differentiable is a different exponent, written `∞`. A real-analytic function on $\mathbb{R}^3$ with compact support is identically zero, so no family with $N\ge1$ satisfies the hypotheses, and for $N=0$ the inequality reads $0\le0$; this is all that the accepted proof shows. The file's docstring says "smooth compactly supported functions", and the pull request that added it (Formal Conjectures #11391) gives the class as $C_c^\infty(\mathbb{R}^3,\mathbb{C})$, so $C^\infty$ was intended, and with that exponent the argument fails. The result is therefore a formalization issue and gives no information on the three-dimensional Lieb–Thirring conjecture, for which our search found neither a proof nor a disproof (the preprint of Peteranderl, arXiv:2612.37724, treats exponent $\gamma=1$ only in sufficiently large dimensions). The mathematics used is textbook, and the same slip had already been reported for other formal statements, for example in open-math-agents issues #198286 and #220590 and in Ilin, arXiv:2603.15929, section 6.3. No earlier report for this file was found in our search, and the upstream file still had the exponent `⊤` on 25 December 2026.

## Suggested correction of the formal statement

In the statement of `lieb_thirring_3d_conjecture`, replace `ContDiff ℝ ⊤ (ψ i)` by `ContDiff ℝ ∞ (ψ i)`. The file already contains `open scoped ContDiff`, which provides the notation `∞` for infinitely differentiable, and other files of the repository use the same form. The statement then ranges over $L^2$-orthonormal families in $C_c^\infty(\mathbb{R}^3,\mathbb{C})$, as its docstring says, and the accepted proof no longer applies. We have not compiled this change.

A small test lemma showing that the hypotheses can be satisfied for $N=1$, for example by a normalised smooth bump function, would guard against the same slip.

## The argument in words

**Notation.** For $\psi_1,\dots,\psi_N:\mathbb{R}^3\to\mathbb{C}$ put
$\rho=\sum_j|\psi_j|^2$, $\;T(\psi)=\sum_j\int_{\mathbb{R}^3}\sum_{k=1}^3|\partial_k\psi_j|^2\,dx$, $\;K=\frac35(6\pi^2)^{2/3}$.

**Formal statement.** Let $N\ge0$ be an integer and let $\psi_1,\dots,\psi_N$ be such that

- (a) each $\psi_j$ satisfies `ContDiff ℝ ⊤` and has compact support;
- (b) $\int\psi_i\,\overline{\psi_j}\,dx=1$ if $i=j$ and $0$ otherwise.

Then $K\int\rho^{5/3}\,dx\le T(\psi)$.

**What (a) means.** In the Mathlib version used, the smoothness exponents are the natural numbers, then $\infty$, then a largest element $\omega$. The symbol `⊤` denotes the largest element, so here it is $\omega$. `ContDiff ℝ ⊤ f` is equivalent to $f$ being real-analytic on the whole space, that is, near every point $f$ is the sum of a convergent power series (Mathlib: `contDiff_omega_iff_analyticOnNhd`). So (a) says that each $\psi_j$ is real-analytic on $\mathbb{R}^3$ and has compact support.

**Lemma.** If $\varphi:\mathbb{R}^3\to\mathbb{C}$ is real-analytic and has compact support, then $\varphi=0$.

*Proof.* Let $S$ be the support of $\varphi$, the closure of $\{x:\varphi(x)\ne0\}$. The set $S$ is compact and $\mathbb{R}^3$ is not, so there is a point $z_0\notin S$. The complement of $S$ is open and $\varphi$ vanishes on it, so $\varphi=0$ in a neighbourhood of $z_0$. By the identity theorem for real-analytic functions on the connected space $\mathbb{R}^3$, $\varphi=0$ everywhere. $\square$

The Lean proof takes the identity theorem from Mathlib. Here is a direct check of the case used. Fix $x\in\mathbb{R}^3$ and set $g(t)=\varphi(z_0+t(x-z_0))$ for $t\in\mathbb{R}$. This is a real-analytic function of one variable that vanishes for small $|t|$. Let $Z$ be the set of $t$ at which $g$ and all its derivatives vanish.

- $Z$ contains $0$.
- $Z$ is closed, because $g$ and its derivatives are continuous.
- $Z$ is open: at a point of $Z$ the Taylor series of $g$ is zero, and that series represents $g$ nearby, so $g$ vanishes near that point.

Since $\mathbb{R}$ is connected, $Z=\mathbb{R}$, and $\varphi(x)=g(1)=0$.

**Case $N\ge1$.** By the Lemma, $\psi_1=0$, so $\int\psi_1\overline{\psi_1}\,dx=0$. But (b) with $i=j=1$ says that this integral equals $1$. This is a contradiction, so no family with $N\ge1$ satisfies the hypotheses, and there is nothing to prove.

**Case $N=0$.** The sums defining $\rho$ and $T$ are empty. Hence $\rho=0$, $\rho^{5/3}=0$, and both sides of the inequality are $0$. $\blacksquare$

**Why this does not reach the conjecture.** For $N\ge1$ the constant $K$, the exponent $5/3$ and the gradient are never used; the hypotheses contradict each other, so any conclusion would follow. For $C^\infty$ functions the Lemma is false. The function equal to $\exp(-1/(1-|x|^2))$ for $|x|<1$ and to $0$ elsewhere is $C^\infty$, has compact support and is not zero. Normalised translates of it with disjoint supports form orthonormal families of every size $N$. The conjecture concerns such $C_c^\infty$ families, and the argument above says nothing about them.

## Has it been done before?

No earlier solution was found in two separate literature searches (December 2026).

- Formal statement (Formal Conjectures, main branch, read 25 December 2026): https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/LiebThirring3DConjecture.lean
- Pull request that added the statement, giving the intended class as C_c^∞(ℝ³, ℂ): https://github.com/google-deepmind/formal-conjectures/pull/11391
- Mathlib pull request #17152, 'update the ContDiff definition to integrate analytic functions in the hierarchy' (closed as merged 29 November 2024): https://github.com/leanprover-community/mathlib4/pull/17152
- Mathlib documentation, Mathlib.Analysis.Calculus.ContDiff.Defs (ContDiff, contDiff_omega_iff_analyticOnNhd): https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/ContDiff/Defs.html
- Mathlib, Mathlib/Analysis/Analytic/Uniqueness.lean, AnalyticOnNhd.eq_of_eventuallyEq (identity principle used in the Lean proof)
- AIM problem 018, the three-dimensional Lieb-Thirring constant (listed there as open, last checked 8 September 2026): https://github.com/MColbrook/AIM/blob/main/problems/018-lieb-thirring-three-dimensional.md
- L. Schimmer, The state of the Lieb-Thirring conjecture, arXiv:2203.06051
- L. Read and M. R. Schulz, The sharp one-dimensional Lieb-Thirring inequality for the sum of eigenvalues, arXiv:2609.10478
- J. W. Peteranderl, Sharp Lieb-Thirring inequalities via compensated dimensional lifting, arXiv:2612.37724 (22 December 2026)
- Same slip in another formal statement (compactly supported, normalised test functions), 5 December 2026: https://github.com/lefttosolve2/open-math-agents/issues/198286
- Same slip in another formal statement (compactly supported orthonormal families), 7 December 2026: https://github.com/lefttosolve2/open-math-agents/issues/220590
- V. Ilin, Semi-Autonomous Formalization of the Vlasov-Maxwell-Landau Equilibrium, arXiv:2603.15929, section 6.3 (the same reading of ContDiff ℝ ⊤ as analytic)

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51723108438

Checked type:

```lean
∀ (N : Nat) (ψ : Fin N → EuclideanSpace Real (Fin 3) → Complex),
  (∀ (i : Fin N), And (ContDiff Real WithTop.top.top (ψ i)) (HasCompactSupport (ψ i))) →
    LiebThirring3DConjecture.IsL2Orthonormal ψ →
      Real.instLE.le
        (instHMul.hMul LiebThirring3DConjecture.thomasFermiConstant3D
          (MeasureTheory.integral measureSpaceOfInnerProductSpace.volume fun x =>
            instHPow.hPow (LiebThirring3DConjecture.totalDensity ψ x) (5 / 3)))
        (LiebThirring3DConjecture.kineticEnergy ψ)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
