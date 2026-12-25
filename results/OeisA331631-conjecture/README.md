# OEIS A331631 is a permutation of the positive integers: a further Lean proof of a known result

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `OeisA331631.conjecture` in [`FormalConjectures/OEIS/331631.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/OEIS/331631.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

OEIS A331631 (E. Angelini and C. Dubois, January 2020) is built in blocks: take the least positive integer $S$ not yet used, append $S, 3S, 9S, \dots$ up to and including the first term after $S$ whose decimal expansion contains that of $S$, and repeat; the entry conjectures that the result is a permutation of the positive integers. The formal theorem states that there is a sequence $a(0), a(1), \dots$ following this rule, with every block finite, which is injective and takes every positive integer as a value. Induction on the blocks shows that the rule determines the sequence, and all its terms are positive, so this is exactly the OEIS conjecture with indices starting at 0 instead of 1; the proof uses no edge case of the definitions, and a direct implementation of the formal rule reproduces all 14,999 terms of the OEIS table. The result is not new. The earliest proof of this exact statement that we found is a manuscript by W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, dated 5 November 2026 and posted on 6 November 2026 in issue #7826 of Formal Conjectures, where a Lean proof of the same formal statement was added the same day; it uses Euler's theorem to show that the blocks are finite. Even earlier, since January 2020, the comments of OEIS A331440 have contained a proof of the corresponding theorem for doubling instead of tripling (the part that every number appears is credited to Keith F. Lynch), and the proof given here is essentially that argument with 3 in place of 2. Four further Lean proofs were posted between 27 November and 16 December 2026 (see the references); we read all five earlier Lean files but did not recompile them. This entry is therefore a further machine-checked proof of a known result, with no claim of priority or of a new method.

## The argument in words

**Notation.** For positive integers $s$ and $v$, say that $v$ *contains* $s$ if the decimal string of $s$ occurs as consecutive digits in the decimal string of $v$. A sequence $a(0), a(1), \dots$ *follows the rule* if there are block starts $b(0) = 0, b(1), b(2), \dots$ and exponents $e(0), e(1), \dots$ such that for every $p \ge 0$, writing $s_p = a(b(p))$ for the seed of block $p$:

1. $s_p$ is the least positive integer not among $a(0), \dots, a(b(p)-1)$;
2. $e(p)$ is the least integer $e \ge 1$ such that $3^e s_p$ contains $s_p$;
3. $a(b(p)+j) = 3^j s_p$ for $0 \le j \le e(p)$;
4. $b(p+1) = b(p) + e(p) + 1$.

We show that such a sequence exists, and that every such sequence is injective and takes every positive integer as a value.

**Step 1: every block is finite.** Let $s \ge 1$. We look for $n \ge 1$ such that the decimal expansion of $3^n s$ begins with that of $s$.

The number $\theta = \log_{10} 3$ is irrational: $\theta = p/q$ with integers $p, q \ge 1$ would give $3^q = 10^p$, an odd number equal to an even one. Hence the integer multiples of $\theta$ are dense modulo 1, and since $\mathbb{R}/\mathbb{Z}$ is a compact group, the multiples $n\theta$ with $n = 0, 1, 2, \dots$ are already dense.

Put $\delta = \log_{10}(1 + 1/s)$, so that $0 < \delta < 1$. By density there are $n \ge 0$, an integer $m$ and a real $t$ with $0 < t < \delta$ and $n\theta = m + t$. Since $m = n\theta - t > -1$, we have $m \ge 0$. Also $n \ne 0$, because $n = 0$ would give $m = -t < 0$. Therefore $3^n = 10^m \cdot 10^t$ with $1 < 10^t < 1 + 1/s$, and multiplying by $s$ gives

$s \cdot 10^m \le 3^n s < (s+1) \cdot 10^m$.

So $3^n s = s \cdot 10^m + r$ with $0 \le r < 10^m$, which means that the decimal expansion of $3^n s$ is that of $s$ followed by $m$ more digits. Hence some exponent $e \ge 1$ has the property that $3^e s$ contains $s$. Let $E(s)$ be the least one.

**Step 2: a sequence following the rule exists.** Let $H_0$ be the empty list. Given a finite list $H_k$, let $s$ be the least positive integer not in it, and let $H_{k+1}$ be $H_k$ followed by $s, 3s, \dots, 3^{E(s)} s$. Each $H_k$ is an initial segment of $H_{k+1}$ and has length at least $k$, so the lists define one infinite sequence. It follows the rule, with $b(k)$ equal to the length of $H_k$ and $e(k) = E(s)$ for the seed $s$ chosen at stage $k$.

From now on let $a$ be any sequence that follows the rule.

**Step 3: the seeds increase strictly.** The seed $s_{p+1}$ is positive and does not occur before position $b(p+1)$, hence not before position $b(p)$ either. By the minimality in rule 1, $s_p \le s_{p+1}$. The two are different, because $s_p = a(b(p))$ does occur before position $b(p+1)$.

**Step 4: no value is repeated.** By rule 4, every index has the form $b(p) + j$ with $0 \le j \le e(p)$. Within one block the values $3^j s_p$ are distinct. Suppose blocks $p < q$ share a value, say $3^i s_p = 3^j s_q$ with $i \le e(p)$ and $j \le e(q)$. Since $s_p < s_q$, this forces $i > j$, and so $s_q = 3^{i-j} s_p$ with $0 < i - j \le e(p)$. By rule 3, $s_q$ is already a term of block $p$. This contradicts rule 1 for block $q$.

**Step 5: every positive integer occurs.** If some $k \ge 1$ never occurred, it would be missing at the start of every block, and rule 1 would give $s_p \le k$ for all $p$. This is impossible for a strictly increasing sequence of integers. This completes the proof.

**Remarks.** The digit condition is used only in Step 1; Steps 3 to 5 work for blocks of any finite lengths. In the Lean file, the density statements in Step 1 are taken from Mathlib, and Steps 3 to 5 are proved for every sequence that follows the rule. The earlier manuscript of Howe, Huffman, Kohlmeyer and Kruer replaces Step 1 by Euler's theorem: if $s$ has $d$ digits, then $3^{4 \cdot 10^{d-1}} \equiv 1 \pmod{10^d}$, so $3^{4 \cdot 10^{d-1}} s$ ends with the digits of $s$.

## Has it been done before?

Yes. See the references.

- E. Angelini and C. Dubois, OEIS A331631 (23 January 2020), source of the conjecture: https://oeis.org/A331631
- OEIS A331440, the doubling version, with a proof in the comments since January 2020 (Theorem 1, every number appears, credited to Keith F. Lynch, 4 January 2020; Theorem 2, no number is repeated): https://oeis.org/A331440
- W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, A Greedy Tripling Sequence Is a Permutation of the Positive Integers, manuscript dated 5 November 2026, attached to Formal Conjectures issue #7826 (6 November 2026): https://github.com/google-deepmind/formal-conjectures/issues/7826
- Lean proof of the same formal statement, posted in that issue by the GitHub account JENW1N on 6 November 2026: https://github.com/google-deepmind/formal-conjectures/issues/7826#issuecomment-6676713063
- Lean proof by the GitHub account rleshner in the open-math-agents repository (Left to Solve), merged on 27 November 2026: https://github.com/lefttosolve2/open-math-agents/pull/851
- Lean proof by the GitHub account wiseguy325, Formal Conjectures pull request #8625 (29 November 2026): https://github.com/google-deepmind/formal-conjectures/pull/8625
- Lean proof by the GitHub account 0x-Apollyon, Formal Conjectures pull request #9282 (4 December 2026): https://github.com/google-deepmind/formal-conjectures/pull/9282, also at https://github.com/0x-Apollyon/oeis-a331631-proof
- Lean proof by the GitHub account King-ty in the goldbach-proofs repository, merged on 16 December 2026: https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11653
- The formal statement, Formal Conjectures pull request #7209 (merged 21 October 2026): https://github.com/google-deepmind/formal-conjectures/pull/7209

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51724331054

Checked type:

```lean
Exists fun a =>
  And (OeisA331631.FollowsRule a) (And (Function.Injective a) (∀ (k : Nat), GT.gt k 0 → Exists fun n => Eq (a n) k))
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
