# Erdős 820, `Erdos820.erdos_820.variants.log_log_exponent`

## Formal statement
```
∃ c > (0:ℝ), ∀ ε > 0,
  (∃ᶠ n in atTop, exp (n ^ ((c-ε)/log(log n))) < H n) ∧
  ∀ᶠ n in atTop, H n < exp (n ^ ((c+ε)/log(log n)))
```
Here H(n) = sInf {l | ∃ k, 2 ≤ k ∧ k < l ∧ Coprime (k^n-1) (l^n-1)}.

## Claim
The statement is true. It follows from:
(i) an elementary sieve upper bound, now compiled sorry-free in Lean on our checker's Mathlib; and
(ii) the Adleman–Pomerance–Rumely theorem (Annals of Math. 117 (1983), 173–206): for some c₂ > 0, ω*(n) := #{p prime : p-1 | n} > exp(c₂ log n / log log n) for infinitely many n.

I checked in Lean that the target follows from (ii). Only (ii) itself is not formalized. It is a deep analytic theorem and is not in Mathlib. So there is **no unconditional Lean proof**, and nothing was submitted to the checker.

## Argument
1. **Upper half.** Fix n ≥ 2. Then k = 2 is not in K's set, so K(n) ≥ 3, and the pair (2, K(n)) puts K(n) in H's set. Hence H(n) ≤ K(n). A sieve argument (Bonferroni/CRT over residues mod the primes p | 2ⁿ-1, with at most gcd(n, p-1) bad residues each) gives K(n) ≤ exp(50 τ(n) log² n). Since τ(n) ≤ n^{(log 2+o(1))/log log n}, this yields: for every ε > 0, eventually K(n) < exp(n^{(log 2+ε)/log log n}).
   The Lean proof of this step is the inline proof that FC PR 8871 once carried (commit c7aecafb^ in /root/lab/fc-main, the "TwoPowUpperProof" namespace, credited to the Palomar/OMA submission). I adapted it to the current Mathlib in four places: `prod_le_prod` became `prod_le_prod₀`, and one lemma was renamed. I added `H_le_K` and `H_upper`.
2. **Lower half from APR.** Fix n ≥ 1, and take k < l = H(n) from `H_spec`, with gcd(kⁿ-1, lⁿ-1) = 1. Let p be a prime with p-1 | n. If p ∤ k, Fermat gives p | kⁿ-1, and the same holds for l. Both cannot hold, so p | kl. The product of these distinct primes divides kl, so 2^{ω*(n)} ≤ kl < H(n)². Now suppose ω*(n) > X := n^{c/log log n}. Also X ≥ 9 eventually, since log n/log log n → ∞. Put Y = n^{(c/2)/log log n}, so Y² = X and Y ≥ 3. Then log H(n) > (log 2/2) X ≥ Y, that is, H(n) > exp(n^{(c/2)/log log n}). This holds for infinitely many n.
3. **Reduction.** Let S = {x : exp(n^{x/loglog n}) < H n frequently}. For n ≥ 3, loglog n > 0, so the map x ↦ exp(n^{x/loglog n}) is strictly increasing in x. Hence S is closed downwards. S contains c₂/2 > 0. By the upper half, S is bounded above by the upper constant. Take c = sup S > 0.
   - For ε > 0, some x ∈ S has x > c-ε, so c-ε ∈ S.
   - c+ε/2 ∉ S, so eventually H ≤ exp(n^{(c+ε/2)/LL}) < exp(n^{(c+ε)/LL}).

So the formal statement only asks that limsup loglog H · loglog n / log n be finite and positive. It does not ask for the value. Whether the sharp constant is c = log 2 is still open.

## Lean status
File: /home/user/open-math-swarm/work/q10/lean/ErdosProblems_820__erdos_820_variants_log_log_exponent/conditional.lean. It compiles with `--probe`, exit 0, with no sorry, axioms or native_decide. It proves:
```
theorem Swarm.solution_of_APR
    (hAPR : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ))) < ((Pset n).card : ℝ)) :
    type_of% @Erdos820.erdos_820.variants.log_log_exponent
```
Here Pset n = {p < n+2 : p prime, p-1 ∣ n}. For n ≥ 1 its cardinality is ω*(n). n^{c/loglog n} = exp(c log n / loglog n). So hAPR is exactly APR's inequality (1.3), as quoted by Fan–Pollack.

The file also contains the unconditional `Swarm.H_upper`, `Swarm.lower_of_APR`, `Swarm.reduction`, and the K-upper bound `Swarm.TwoPowUpperProof.erdos_820_variants_two_pow_upper`.

I did not submit it, because the file is conditional. The pieces are in low.lean, red.lean and upper_draft.lean in the same folder.

## Sources
- Read: the Fan–Pollack paper, arXiv 2510.14167, abstract and introduction. It states that APR proved (1.3) along a sequence n → ∞, and it gives c₂ = 0.6736 log 2 unconditionally. Also read: the Lean text of the upper-bound proof in the FC git history.
- Not opened: erdosproblems.com/820 (blocked). A search extract says van Doorn sketched the lower bound c/log log n in the comments. Also not opened: the Palomar registry, the OMA PR, and the APR paper itself (I rely on Fan–Pollack's citation of it).

## Remaining uncertainty
The only step without a Lean proof is APR's theorem. It is classical and published, and Fan–Pollack re-prove and sharpen it.
