# The Beck–Fiala conjecture with constant 66: a Lean proof of a known result

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `BeckFiala.beck_fiala_conjecture` in [`FormalConjectures/Wikipedia/BeckFialaConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/Wikipedia/BeckFialaConjecture.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

The theorem is the Beck–Fiala conjecture (1981) as usually stated: there is an absolute constant C > 0 such that, for all n, m, t and all sets S_1, …, S_m ⊆ {1, …, n} with every element in at most t of them, some colouring χ with values ±1 satisfies |Σ_{j∈S_i} χ(j)| ≤ C√t for every i. The formal statement is faithful: C is fixed before n, m, t and the sets, the degree of an element j is the number of indices i with j ∈ S_i (so repeated sets count with multiplicity), and the one degenerate case, t = 0, is trivial and is treated separately. The Lean proof gives C = 66. It is not a new result: S. Guo, E. X. Fang and J. Lu (arXiv:2609.11189, 10 September 2026; they credit the proof to the Odin Automatic AI Research Agent) proved the stronger Komlós conjecture and state the Beck–Fiala bound 3√(2πt) as Corollary 1.2, and S. R. Karingula and S. Lovett (arXiv:2609.20979, 17 September 2026) gave an elementary proof with constant 36. The proof here follows the splitting argument of Karingula and Lovett, specialised to set systems and with a different auxiliary distribution. It is not the first formal proof either: G. Dahia's Lean development (Palomar, 18 September 2026) contains the bound 36√t for finite hypergraphs, the repository junwei-lu/Komlos (20 September 2026) contains 3√(2πt), and this same Formal Conjectures statement was proved with constant 36, on the basis of Dahia's code, in the Left to Solve project (27 November 2026) and in Lean4Human (16 December 2026); we read these statements but did not rebuild the proofs. What this entry adds is a separate, self-contained Lean proof that uses none of those libraries; its constant is weaker than the published ones. Formal Conjectures still tags the statement as open; pull request 11214 there (22 December 2026) proposes to mark it solved by deducing it from the Komlós conjecture.

## The argument in words

**Claim.** Let $S_1,\dots,S_m$ be subsets of $\{1,\dots,n\}$ such that every element lies in at most $t$ of them. Then there is a colouring $\chi:\{1,\dots,n\}\to\{-1,1\}$ with $|\sum_{j\in S_i}\chi(j)|\le 66\sqrt t$ for every $i$.

If $t=0$, all the sets are empty and there is nothing to prove. Let $t\ge 1$, and let $v_j\in\{0,1\}^m$ be the incidence vector of $j$: its $i$-th coordinate is $1$ exactly when $j\in S_i$. Each $v_j$ has at most $t$ ones, and the $i$-th coordinate of $\sum_j\varepsilon_jv_j$ is $\sum_{j\in S_i}\varepsilon_j$.

The argument is the splitting argument of Karingula and Lovett, specialised to $0/1$ vectors. One constructs a probability distribution $P$ on the lattice points of a cube $[0,L]^m$, with $L\le 11\sqrt t$, which has at least two thirds of its mass in common with its translate by each $v_j$. One then shows that the mean of such a distribution can be moved by $\frac16\sum_j\varepsilon_jv_j$, for suitable signs $\varepsilon_j$, without leaving the cube.

**Step 1: the distribution.** Let $L=\lceil 10\sqrt t\,\rceil$. Since $\sqrt t\ge 1$, we have $10\sqrt t\le L\le 11\sqrt t$. Put $c=\cos(\pi/L)$, $s(k)=\sin(\pi k/L)$ for integers $0\le k\le L$, and $s(k)=0$ for all other integers $k$. For every integer $k$ we have $s(k)\,(s(k-1)+s(k+1))=2c\,s(k)^2$: for $0<k<L$ this is the addition formula, and otherwise $s(k)=0$. Summing over $k$ gives $\sum_k s(k)s(k+1)=c\sum_k s(k)^2$.

Let $g=s/(\sum_k s(k)^2)^{1/2}$, and for $x\in\mathbb Z^m$ let $f(x)=\prod_i g(x_i)$ and $P(x)=f(x)^2$. Then $P$ is a probability distribution supported in $\{0,\dots,L\}^m$. The sums over $\mathbb Z^m$ factor over the coordinates, so $\rho_j:=\sum_x f(x)f(x+v_j)=c^{h_j}$, where $h_j\le t$ is the number of ones of $v_j$.

From $\cos y\ge 1-y^2/2$, $\pi^2\le 10$ and $L^2\ge 100t$ we get $t(1-c)\le\frac1{20}$. In particular $0\le c\le 1$, and Bernoulli's inequality gives $\rho_j\ge c^t\ge 1-t(1-c)\ge\frac{19}{20}>\frac{33}{35}$.

For real $u,w$ we have $\min(u^2,w^2)\ge\frac{35}{12}uw-\frac{25}{24}(u^2+w^2)$, because $u^2$ minus the right-hand side is $\frac1{24}(7u-5w)^2$ and $w^2$ minus the right-hand side is $\frac1{24}(5u-7w)^2$. Take $u=f(x)$, $w=f(x+v_j)$ and sum over $x$:

(1) $\sum_x\min(P(x),P(x+v_j))\ge\frac{35}{12}\rho_j-\frac{25}{12}\ge\frac{33}{12}-\frac{25}{12}=\frac23$.

**Step 2: from overlap to signs.**

**Lemma** (Lemma 1.4 of Karingula and Lovett, in a slightly more abstract form). Let $P$ be a finitely supported probability distribution on a set $X$, let $E$ be a real vector space and $\mathrm{pos}:X\to E$ a map. Let $\sigma_1,\dots,\sigma_n$ be pairwise commuting permutations of $X$, and let $d_1,\dots,d_n\in E$ satisfy $\mathrm{pos}(\sigma_ix)=\mathrm{pos}(x)+2d_i$ for all $x$. Suppose that for each $i$ there is a function $H_i$ on $X$ with $0\le H_i(x)\le\min(P(x),P(\sigma_ix))$ for all $x$ and $\sum_xH_i(x)\ge\frac23$. Then there are signs $\varepsilon_i$ such that $\mu+\frac13\sum_i\varepsilon_id_i$ lies in the convex hull of $\mathrm{pos}(\operatorname{supp}P)$, where $\mu=\sum_xP(x)\,\mathrm{pos}(x)$.

*Proof.* Induction on $n$, for all $X,E,P,\dots$ at once. For $n=0$, $\mu$ is a convex combination of points of $\mathrm{pos}(\operatorname{supp}P)$. Let $n\ge 1$, write $\tau=\sigma_1$ and $d=d_1$, and let $K$ be the convex hull of $\mathrm{pos}(\operatorname{supp}P)$.

*Splitting.* For a finitely supported function $Q\ge 0$ on $X$, define $Q'$ on $X\times\{0,1\}$ by $Q'(x,0)=\frac12\max(Q(x),Q(\tau x))$ and $Q'(x,1)=\frac12\min(Q(x),Q(\tau x))$. Since $Q'(x,0)+Q'(x,1)=\frac12(Q(x)+Q(\tau x))$, the total mass of $Q'$ equals that of $Q$. Since maximum and minimum are monotone, the following holds: if a map $s:X\to X$ commutes with $\tau$ and $Q(x)\le R(s(x))$ for all $x$, then $Q'(x,b)\le R'(s(x),b)$ for all $x$ and $b$.

Place the state $(x,b)$ at the point $\mathrm{pos}'(x,b)=(\mathrm{pos}(x)+d,\,b)$ of $E\times\mathbb R$. Its first component is the midpoint of $\mathrm{pos}(x)$ and $\mathrm{pos}(\tau x)$. The mean of $P'$ is $(\mu,\beta)$ with $\beta=\frac12\sum_x\min(P(x),P(\tau x))\ge\frac12\sum_xH_1(x)\ge\frac13$. (In the first component the shifts by $+d$ and $-d$ cancel after re-indexing by $\tau$.)

*Induction step.* Apply the induction hypothesis to $P'$, with the permutations $(x,b)\mapsto(\sigma_ix,b)$, the vectors $(d_i,0)$ and the functions $H_i'$, for $i\ge 2$. The functions $H_i'$ are admissible: monotonicity with $s=\mathrm{id}$ and with $s=\sigma_i$ gives $H_i'(x,b)\le P'(x,b)$ and $H_i'(x,b)\le P'(\sigma_ix,b)$, and the mass of $H_i'$ is still at least $\frac23$. We obtain signs $\varepsilon_2,\dots,\varepsilon_n$ such that $(p,\beta)$ lies in the convex hull of $\mathrm{pos}'(\operatorname{supp}P')$, where $p=\mu+\frac13\sum_{i\ge 2}\varepsilon_id_i$.

*The last sign.* Let $G$ be the set of all $(y,b)\in E\times\mathbb R$ for which there is a real $a$ with $|a|\le 1-b$, $y+(a+b)d\in K$ and $y+(a-b)d\in K$. This set is convex, because $K$ and the absolute value are convex. It contains $\mathrm{pos}'(\operatorname{supp}P')$: for a state $(x,1)$ in the support, both $\mathrm{pos}(x)$ and $\mathrm{pos}(\tau x)$ belong to $K$, and $a=0$ works; for a state $(x,0)$ in the support, at least one of them does, and $a=-1$ or $a=1$ works. Hence $(p,\beta)\in G$. So there is a real $a$ with $|a|\le 1-\beta$ such that $p+qd\in K$ for $q=a-\beta$ and $q=a+\beta$, and therefore for all $q$ in between.

If $a\ge 0$, then $a-\beta\le 1-2\beta\le\frac13\le\beta\le a+\beta$, so $q=\frac13$ is allowed and we take $\varepsilon_1=1$. If $a\le 0$, then by symmetry $q=-\frac13$ is allowed and we take $\varepsilon_1=-1$. $\square$

**Step 3: conclusion.** Apply the lemma with $X=\mathbb Z^m$, $E=\mathbb R^m$, $\mathrm{pos}(x)=x$, the distribution $P$ of Step 1, $\sigma_j(x)=x+v_j$, $d_j=\frac12v_j$ and $H_j(x)=\min(P(x),P(x+v_j))$. The hypothesis on $H_j$ is (1). This gives signs $\varepsilon_j$ such that $\mu+\frac16\sum_j\varepsilon_jv_j$ lies in $[0,L]^m$. The mean $\mu$ lies there too, so every coordinate of $\sum_j\varepsilon_jv_j$ has absolute value at most $6L\le 66\sqrt t$. Take $\chi(j)=\varepsilon_j$. $\blacksquare$

**Remarks.** Where Step 1 uses squared sine weights on the integers, Karingula and Lovett use a squared tent density rounded to a rational grid. The sine weights are a discrete form of the product cosine-squared density used by Guo, Fang and Lu (their Lemma 2.4, after Smirnov and Vershynin). The constant $66$ is not optimised. For instance, $\mu$ is the centre of the cube, so the last step would give $3L$ in place of $6L$; the Lean file does not use this.

**Names in the Lean file.** Step 1: `sw_rec`, `sw_corr`, `exists_weight`, `wt_norm`, `wt_corr`, `overlap`. Splitting: `splitP` and the lemmas whose names begin with `splitP_`. The set $G$ and the last sign: `Good`, `good_convex`, `exists_sign`. The lemma: `signed_sum`. Step 3 and the case $t=0$: `solution`.

## Has it been done before?

Yes. See the references.

- S. Guo, E. X. Fang, J. Lu, Vector Balancing via Directional Total Variation, arXiv:2609.11189 (10 September 2026). First proof: Theorem 1.1 (Komlós conjecture, constant 3√(2π)) and Corollary 1.2 (Beck–Fiala bound 3√(2πt)). https://arxiv.org/abs/2609.11189
- S. R. Karingula, S. Lovett, An elementary proof of the Komlós conjecture, arXiv:2609.20979 (v1 17 September 2026, v2 22 September 2026). Theorem 1.2 (constant 36); Lemma 1.4, Definition 3.1 and Claim 3.2 are the splitting argument used here. https://arxiv.org/abs/2609.20979
- J. Beck, T. Fiala, "Integer-making" theorems, Discrete Applied Mathematics 3 (1981), 1–8. Source of the conjecture. https://doi.org/10.1016/0166-218X(81)90022-6
- B. Bukh, An improvement of the Beck–Fiala theorem, Combinatorics, Probability and Computing 25 (2016), 380–398, arXiv:1306.6081. States the conjecture as f(d) = O(√d), where f(d) is the largest discrepancy of a set family of maximum degree at most d; the Lean statement was compared with this formulation. https://arxiv.org/abs/1306.6081
- G. Dahia, Komlós conjecture, Lean 4 formalization of the Karingula–Lovett proof, including the Beck–Fiala bound 36√t for finite hypergraphs; Palomar entry PALOMAR-2026-09-18-000003 (18 September 2026). https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-18-000003 and https://github.com/gdahia/Komlos
- junwei-lu/Komlos, Lean 4 formalization of the Guo–Fang–Lu proof, theorem Komlos.beck_fiala with bound 3√(2πt) (20 September 2026). https://github.com/junwei-lu/Komlos
- Left to Solve (open-math-agents), pull request 5699: Lean proof of the same declaration BeckFiala.beck_fiala_conjecture with constant 36, adapted from Dahia's formalization (merged 27 November 2026). https://github.com/lefttosolve2/open-math-agents/pull/5699
- Lean4Human, Beck–Fiala conjecture, pull request 2: Lean proof of a verbatim copy of the statement with constant 36, using Dahia's formalization (merged 16 December 2026). https://github.com/lean4human/L4H-20261215-233039-D8A4-BeckFialaConjecture/pull/2
- Formal Conjectures, pull request 6450 (merged 21 September 2026): marks the Komlós conjecture as solved, with a linked Lean proof following Karingula and Lovett. https://github.com/google-deepmind/formal-conjectures/pull/6450
- Formal Conjectures, pull request 11214 (opened 22 December 2026, not merged when checked): deduces this statement from the Komlós conjecture, whose proof is not contained in that repository. https://github.com/google-deepmind/formal-conjectures/pull/11214
- L. Hollom, Proving the Komlós conjecture slowly, arXiv:2611.03427 (v2, 11 December 2026). Exposition and history. https://arxiv.org/abs/2611.03427

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51725697140

Checked type:

```lean
Exists fun C =>
  And (Real.instLT.lt 0 C)
    (∀ (n m t : Nat) (S : Fin m → Finset (Fin n)),
      (∀ (j : Fin n), instLENat.le (Finset.filter (fun i => SetLike.instMembership.mem (S i) j) Finset.univ).card t) →
        Exists fun χ =>
          And (∀ (j : Fin n), Or (Eq (χ j) 1) (Eq (χ j) (-1)))
            (∀ (i : Fin m), Real.instLE.le (abs ((S i).sum fun j => χ j)) (instHMul.hMul C t.cast.sqrt)))
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
