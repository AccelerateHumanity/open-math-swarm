# Prime gap tug of war (OEIS A092243): a positive score beyond n = 250000, known since 2004

**Already solved elsewhere.** Settles the problem as its source states it, but somebody else did it first (see below). This is a further Lean proof.

Statement: `OeisA92243.conjecture1` in [`FormalConjectures/OEIS/92243.lean`](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/OEIS/92243.lean) (tagged `research open` at commit `5f2098d`). It is proved here in Lean.

## What was shown

Let $p_0=2, p_1=3,\dots$ be the primes, $g_k=p_k-p_{k-1}$ the $k$-th prime gap, and $a(n)=\sum_{k=2}^{n}\operatorname{sign}(g_k-g_{k-1})$, with $a(n)=0$ for $n\le 1$; this is the score of [OEIS A092243](https://oeis.org/A092243). The theorem says that $a(n)>0$ for some $n>250000$, which is exactly the first question in J. L. Pe's entry; the formal definitions agree with the entry, and no edge case is used (the truncated subtraction is only ever applied to $p_k>p_{k-1}$). The proof is a finite computation with witness $n=261150$, the index for which $p_n=3666581$; there $a(n)=1$. The answer has been public since 2004: in replies to C. Rivera's [Prime Puzzle 271](https://www.primepuzzles.net/puzzles/puzz_271.htm), Jeff Heleen, Faride Firoozbakht, Johann Wiesenbauer and Enoch Haga all reported $n=261150$ (the [archived page](https://web.archive.org/web/20040822174006/http://www.primepuzzles.net/puzzles/puzz_271.htm) was last modified on 19 June 2004), and N. J. A. Sloane's [table](https://oeis.org/A092243/a092243_1.txt), linked from the OEIS entry since 2016, contains $a(261150)=1$. So the question was already settled when it was added to Formal Conjectures as open in August 2026. Complete Lean proofs were also posted before this one, by GitHub users mrigankswork ([repository](https://github.com/mrigankswork/oeis-a092243-lean), 26 November 2026 with `native_decide`, kernel-only on 27 November; [issue #8403](https://github.com/google-deepmind/formal-conjectures/issues/8403)), VinnyMo ([open-math-agents #1002](https://github.com/lefttosolve2/open-math-agents/pull/1002), 27 November 2026, kernel-only) and wiseguy325 ([pull request #8626](https://github.com/google-deepmind/formal-conjectures/pull/8626), 29 November 2026). What is shown here is a later, separately written kernel-checked proof of the same fact; it says nothing about the entry's other questions (whether the score is bounded, and whether it is positive or negative infinitely often).

## The argument in words

Write $p_0=2,p_1=3,\dots$ for the primes, $g_k=p_k-p_{k-1}$ and $a(n)=\sum_{k=2}^{n}\operatorname{sign}(g_k-g_{k-1})$. Put $T=3666581$ and $J=72$. The number $T$ is prime; let $n$ be the number of primes below $T$, so that $p_n=T$.

**Reduction to counting.** For $2\le k\le n$, the $k$-th term of the sum compares the two gaps on either side of the prime $q=p_{k-1}$, and $k\mapsto p_{k-1}$ is a bijection from $\{2,\dots,n\}$ onto the primes $q$ with $3\le q<T$. For such $q$ let $\ell(q)$ and $r(q)$ be the distances to the previous and to the next prime. Define

- $U$: the set of these $q$ for which some $i\le J$ satisfies $\ell(q)\le i<r(q)$;
- $D$: the set of these $q$ for which some $i\le J$ satisfies $r(q)\le i<\ell(q)$, together with those that have no prime within distance $J$ on either side.

If $q\in U$, then $r(q)>\ell(q)$. If $r(q)<\ell(q)$, then $q\in D$: take $i=r(q)$ when $r(q)\le J$, and otherwise both distances exceed $J$. Hence $[q\in U]-[q\in D]\le \operatorname{sign}(r(q)-\ell(q))$ for every $q$, and summing over $q$ gives
$$a(n)\ \ge\ |U|-|D|.$$
So three finite facts suffice: $T$ is prime, there are more than $250000$ primes in $[3,T)$ (hence $n>250000$), and $|U|>|D|$ (hence $a(n)>0$).

**The computation.** A finite set of natural numbers is coded by the integer whose binary digits are its indicator function. Unions, differences and shifts of sets then become single operations on integers of fewer than 4 million bits.

- *Sieve.* The integer $(2^{qm}-1)/(2^q-1)$ codes $\{0,q,\dots,(m-1)q\}$. Remove from $[0,N)$ the numbers $0$ and $1$ and all proper multiples $2q,3q,\dots$ of the elements $q\ge 2$ of a set $B$. What remains is exactly the set of primes below $N$, provided $B$ contains every prime $q$ with $q^2<N$, because a composite $i$ has a prime factor $q$ with $q^2\le i$. This is used twice: first with $B=\{0,\dots,63\}$ to get the primes below $2100$, then with those primes to get all primes up to $T$ (note that $T+1\le 2050^2$).
- *The sets $U$ and $D$.* The positions with a prime at distance at most $i$ on the left (or on the right) form the union of the shifts of the set of primes by $1,\dots,i$. Doing this for $i\le 72$ and combining the results by set operations gives $U$ and $D$.
- *Counting.* The elements of a set in one residue class modulo $19$ are counted by a single reduction modulo $2^{19}-1$: one has $\sum_j b_j2^{19j}\equiv\sum_j b_j$ for digits $b_j\in\{0,1\}$, and there are at most $200000<2^{19}-1$ digits, so the remainder is the exact count. The $19$ classes together cover $[0,3800000)$, which contains $[0,T)$.

The correctness of the sieve, of the counting method and of the inequality $a(n)\ge|U|-|D|$ is proved in Lean by general lemmas. The three finite facts are combined into one Boolean test, which Lean's kernel evaluates to true (`decide +kernel`, no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`).

**Actual values.** The Lean theorem records only that $n>250000$ and $a(n)>0$. A separate computation outside Lean gives $n=261150$, $|U|=126044$ and $|D|=126043$. No prime $q$ with $3\le q<T$ has both neighbouring gaps larger than $72$, so the inequality is an equality and $a(261150)=1$. This agrees with the OEIS table, and $261150$ is the least $n>250000$ with a positive score.

## Has it been done before?

Yes. See the references.

- J. L. Pe, sequence A092243, On-Line Encyclopedia of Integer Sequences, 19 February 2004 (source of the question): https://oeis.org/A092243
- C. Rivera, Puzzle 271, Prime gap tug of war, The Prime Puzzles & Problems Connection, 2004 (replies by J. Heleen, F. Firoozbakht, J. Wiesenbauer and E. Haga give n = 261150): https://www.primepuzzles.net/puzzles/puzz_271.htm ; archived copy of 22 August 2004, page last modified 19 June 2004: https://web.archive.org/web/20040822174006/http://www.primepuzzles.net/puzzles/puzz_271.htm
- N. J. A. Sloane, Table of n, a(n) for n = 1..965562, linked from A092243 since March 2016 (contains a(261150) = 1): https://oeis.org/A092243/a092243_1.txt
- J. L. Pe, Prime Gap Tug of War, web page last updated 26 February 2004, cached at OEIS (includes a graph by M. Ganson of every 10,000th value up to n = 10,000,000, which already shows positive scores beyond n = 250000): https://oeis.org/A092243/a092243.pdf
- GitHub user mrigankswork, oeis-a092243-lean (Lean proof, 26 November 2026 with native_decide; kernel-only version 27 November 2026): https://github.com/mrigankswork/oeis-a092243-lean ; announced in formal-conjectures issue #8403: https://github.com/google-deepmind/formal-conjectures/issues/8403
- GitHub user VinnyMo, open-math-agents pull request #1002 (kernel-only Lean proof, 27 November 2026): https://github.com/lefttosolve2/open-math-agents/pull/1002
- GitHub user wiseguy325, formal-conjectures pull request #8626 (Lean proof by a bit-parallel sieve, 29 November 2026): https://github.com/google-deepmind/formal-conjectures/pull/8626
- Formal Conjectures, OEIS/92243.lean (the formal statement): https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/92243.lean

## Check it yourself

- Proof: [`Solution.lean`](Solution.lean)
- Checker record: [`check.json`](check.json). The kernel accepted `Swarm.solution` at exactly the type below with only the axioms `propext`, `Classical.choice`, `Quot.sound`, and a second kernel pass over the whole module (`leanchecker`) succeeded.
- Public check run: https://github.com/AccelerateHumanity/open-math-swarm/actions/runs/51725849175

Checked type:

```lean
Exists fun n => And (GT.gt n 250000) (GT.gt (OeisA92243.a n) 0)
```

## How this was produced

Found, formalized and reviewed by AI agents (Claude, Anthropic). The reviewers are separate agents that check what the statement means, search the literature twice and re-derive the proof. Nobody has peer reviewed it. Corrections are welcome as issues.
