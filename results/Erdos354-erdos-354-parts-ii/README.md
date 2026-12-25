# Erdős Problem 354(ii): the formal statement asks only for some base, and the golden ratio works

**Flaw in a formal statement.** The formal statement does not say what its source means. The Lean proof shows the flaw; the real problem is not settled by it.

Statement: `Erdos354.erdos_354.parts.ii` in [`FormalConjectures/ErdosProblems/354.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/354.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

Let $\alpha,\beta>0$ with $\alpha/\beta$ irrational, and call a sequence of integers complete if every sufficiently large integer is a sum of terms at distinct positions. Graham (1971, Question 12) asked whether $\lfloor\alpha\rfloor,\lfloor\beta\rfloor,\lfloor2\alpha\rfloor,\lfloor2\beta\rfloor,\dots$ is complete, and also about bases below 2; Erdős and Graham (1980, p. 58) put the second question as: "What if 2 is replaced by $\gamma$ where $1<\gamma<2$?" The formal statement asks only whether one base works: there is a $\gamma\in(1,2)$ such that the interleaving of $\lfloor\gamma^n\alpha\rfloor$ and $\lfloor\gamma^n\beta\rfloor$ is complete for all such $\alpha,\beta$. The Lean proof shows that the golden ratio is such a base, for all $\alpha,\beta>0$, whether or not $\alpha/\beta$ is irrational.

We read the source as asking about a given base $\gamma$, and this theorem does not answer that, because the answer depends on the base: Geneson (preprint, 20 September 2026, Corollary 12) gives a $\gamma$ between $6/5$ and $13/10$ and $\alpha,\beta$ with irrational ratio for which all terms are even (a simpler example is at the end of the argument below). The existential version is also weaker than the base-2 question, since $\lfloor(\sqrt2)^{2n}\alpha\rfloor=\lfloor2^n\alpha\rfloor$ shows that a positive answer for base 2 gives one for $\gamma=\sqrt2$; Graham's 1971 wording does have the word *some* before $\gamma$, which may explain the quantifier. The quantifier was already reported in Formal Conjectures issue #6542 (24 September 2026), and pull request #8003, approved in review but not merged when we looked in December 2026, replaces the statement by the one for every base.

The existential statement is not new either: the first proof we found is Kenta Kitamura's Lean proof with $\gamma=\sqrt\varphi$ (GitHub KitaKen1, 5 September 2026, pull request #5286), which uses the same carry argument, and a Lean theorem in the repository ablertcedarian/math (30 November 2026) covers the golden ratio as a special case.

## Suggested correction of the formal statement

Quantify over all bases, and introduce $\gamma$ in the docstring, which at present uses it without saying what it ranges over. Pull request #8003 proposes this form (the version below is adapted from it and was not compiled here):

```lean
/-- What if $2$ is replaced by $\gamma$ where $1 < \gamma < 2$? That is, is the interleaved sequence
complete for every such $\gamma$ and all $\alpha, \beta > 0$ with $\alpha/\beta$ irrational?
The answer is no: Geneson, arXiv:2609.25107, Corollary 12. -/
theorem erdos_354.parts.ii :
    ¬ ∀ γ ∈ Set.Ioo (1 : ℝ) 2, ∀ α > 0, ∀ β > 0, Irrational (α / β) →
      IsAddCompleteNatSeq' (FloorMultiples.interleave α β γ) := by
  sorry
```

The present existential statement can stay as a solved variant, credited to Kitamura. The question that then remains is which bases $\gamma\in(1,2)$ work for all $\alpha,\beta>0$ with irrational ratio; we know of partial classifications only.

## The argument in words

Write $\varphi=(1+\sqrt5)/2$, so $\varphi^2=\varphi+1$, $1<\varphi<2$ and $\varphi$ is irrational. For $a>0$ and $n\ge0$ let $F_a(n)=\lfloor\varphi^n a\rfloor$. We show: for all $\alpha,\beta>0$ there is an integer $S$ such that every integer $k\ge S$ has the form $\sum_{i\in B}F_\alpha(i)+\sum_{i\in C}F_\beta(i)$ with finite sets $B,C\subset\mathbb N$. This is completeness of the interleaved sequence, because $F_\alpha(i)$ and $F_\beta(i)$ sit at the distinct positions $2i$ and $2i+1$.

**Step 1: carries.** Since $\varphi^{n+2}a=\varphi^{n+1}a+\varphi^na$, we have $F_a(n+2)=F_a(n+1)+F_a(n)+\varepsilon_n$ with $\varepsilon_n\in\{0,1\}$. The value $\varepsilon_n=1$ occurs for infinitely many $n$. Suppose instead that $\varepsilon_n=0$ for all $n\ge N$. Then the fractional parts $f_n=\{\varphi^na\}$ satisfy $f_{n+2}=f_{n+1}+f_n$ for $n\ge N$. Any sequence $(u_k)_{k\ge0}$ in $[0,1)$ with $u_{k+2}=u_{k+1}+u_k$ has $u_1=0$: the recurrence gives $u_{k+1}\ge u_1$ for all $k$, hence $u_{k+2}\ge k\,u_1$, and this stays below $1$ for all $k$ only if $u_1=0$. Applied to $(f_{N+k})_k$ and $(f_{N+1+k})_k$, this gives $f_{N+1}=f_{N+2}=0$. So $\varphi^{N+1}a$ and $\varphi^{N+2}a$ are positive integers and their quotient $\varphi$ is rational, a contradiction.

**Step 2: a run of consecutive sums from the first sequence.** Let $n$ be an index with $\varepsilon_n=1$ for $a=\alpha$. Then $F_\alpha(n+1)+F_\alpha(n)$ and $F_\alpha(n+2)$ are two sums with indices in $\{n,n+1,n+2\}$ that differ by exactly $1$. Given $K$, Step 1 provides $K$ such triples of indices that are pairwise disjoint. Choosing one of the two sums in each triple gives all the values $S,S+1,\dots,S+K$, where $S$ is the total of the $K$ smaller choices.

**Step 3: extension by the second sequence.** Let $b_i=F_\beta(i)\ge0$ and $K=b_0+b_1$. Claim: for every $n$, each integer $m$ with $0\le m\le K+\sum_{i<n}b_i$ can be written as $m=j+\sum_{i\in C}b_i$ with $0\le j\le K$ and $C\subset\{0,\dots,n-1\}$.

First, $b_n\le K+1+\sum_{i<n}b_i$ for every $n$: for $n=0,1$ by the choice of $K$, and for $n\ge2$ because $b_n\le b_{n-1}+b_{n-2}+1$. Now use induction on $n$; the case $n=0$ is clear. For the step from $n$ to $n+1$, let $0\le m\le K+\sum_{i\le n}b_i$. If $m\le K+\sum_{i<n}b_i$, apply the induction hypothesis to $m$. Otherwise $0\le m-b_n\le K+\sum_{i<n}b_i$; apply it to $m-b_n$ and add the index $n$ to $C$.

**Step 4: conclusion.** Take $K=b_0+b_1$ and the corresponding $S$ from Step 2. Let $k\ge S$. Since $b_n\to\infty$, we have $k-S\le K+\sum_{i\le n}b_i$ for some $n$, so Step 3 gives $k-S=j+\sum_{i\in C}b_i$ with $0\le j\le K$. By Step 2, $S+j=\sum_{i\in B}F_\alpha(i)$ for some finite $B$. Adding the two equations gives $k=\sum_{i\in B}F_\alpha(i)+\sum_{i\in C}F_\beta(i)$. The irrationality of $\alpha/\beta$ was not used.

**Why this does not settle the question for a general base (not part of the Lean proof).** The following example is Kohlmeyer's and uses Geneson's parity idea. Let $\gamma\in(1,2)$ be the root of $x^6=x^5+x^4+x^3+x^2+x+1$; the other roots lie inside the unit circle, and $\gamma$ is irrational because the equation has no rational root. Define integers by $a_0=\dots=a_5=0$ and $a_{n+6}=a_{n+5}+\dots+a_n+1$. Then $a_n+\frac15$ satisfies the recurrence without the constant term, so $a_n+\frac15=c\gamma^n+o(1)$ with $c>0$. For a large $N$ put $\alpha=2c\gamma^N$ and $\beta=(1+\gamma)\alpha$. Then $\lfloor\gamma^n\alpha\rfloor=2a_{N+n}$ and $\lfloor\gamma^n\beta\rfloor=2(a_{N+n}+a_{N+n+1})$ for all $n\ge0$. So every finite sum is even and no odd integer is represented, although $\alpha/\beta=1/(1+\gamma)$ is irrational.

## Has it been done before?

Yes. See the references.

- R. L. Graham, On sums of integers taken from a fixed sequence, Proc. Washington State Univ. Conf. on Number Theory (1971), 22-40, Question 12, p. 36 (origin of both questions). https://mathweb.ucsd.edu/~ronspubs/71_08_integer_sums.pdf
- P. Erdős and R. L. Graham, Old and New Problems and Results in Combinatorial Number Theory, Monographies de L'Enseignement Mathématique 28 (1980), p. 58 (the question) and p. 54 (definition of complete). https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf
- Erdős Problem 354. https://www.erdosproblems.com/354 (the page named in the Lean file; we could not open it and read its wording only in third-party copies)
- K. Kitamura (GitHub: KitaKen1), A Lean proof of Erdős Problem 354(ii), 5 September 2026: the existential statement with base the square root of the golden ratio; the first proof we found. https://github.com/KitaKen1/erdos-354-part-ii and https://github.com/google-deepmind/formal-conjectures/pull/5286
- J. Geneson, Deletion thresholds and exponential examples for complete sequences, arXiv:2609.25107 (20 September 2026), Corollary 12: a base in (1,2) that fails; first negative answer to the version for every base that we found. https://arxiv.org/abs/2609.25107
- Formal Conjectures issue #6542 (24 September 2026): reports the existential quantifier and names the golden ratio as a witness. https://github.com/google-deepmind/formal-conjectures/issues/6542
- Formal Conjectures pull request #8003 (15 November 2026): states part (ii) for every base and keeps the existential version as a variant. https://github.com/google-deepmind/formal-conjectures/pull/8003
- J. Kohlmeyer (GitHub: JENW1N), Mathematical scope and proof for Erdős 354 (10 October 2026): both readings in Lean, with an explicit failing base; credits Kitamura for the existential one. https://github.com/JENW1N/complete-math-solutions/blob/af9feb6c310f5cea035e4ec34400c43fec01817e/proofs/erdos354/PROOF.md
- ablertcedarian, Lean proofs: complete floor sequences and supercongruences (30 November 2026): theorem trinomial_complete covers every base in (1,2) with r^k = r^j + 1, 0 < j < k, hence the golden ratio; also decides which bases work among Pisot numbers of small degree. Not rebuilt here. https://github.com/ablertcedarian/math
- Y. Yu, Zenodo preprints of 1 and 3 December 2026: stronger statements for the single sequence at the square root of the golden ratio. https://doi.org/10.5281/zenodo.24721003 and https://doi.org/10.5281/zenodo.24765732
- Plasma AI, catalogue page on Problem 354: lists the claims under both readings, and an unverified remark from the problem's discussion thread that a 1989 paper of Hegyvári may already cover the base √2. https://github.com/plasma-ai/erdos/blob/main/wiki/problems/additive_bases/E0354/_index.md

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51729300597

Checked type:

```lean
Exists fun γ =>
  And (Set.instMembership.mem (Set.Ioo 1 2) γ)
    (∀ (α : Real),
      GT.gt α 0 →
        ∀ (β : Real),
          GT.gt β 0 → Irrational (instHDiv.hDiv α β) → IsAddCompleteNatSeq' (Erdos354.FloorMultiples.interleave α β γ))
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
