# Arxiv/1104.1579/CunninghamChain.lean: Jones's conjecture on Cunningham chains

## Formal statements
- `CunninghamChain.infinitely_many_firstKind_chains (k) (hk : 0 < k) : Set.Infinite {p | IsFirstKindChainOfLength p k}`
- `CunninghamChain.infinitely_many_secondKind_chains (k) (hk : 0 < k) : Set.Infinite {p | IsSecondKindChainOfLength p k}`

`IsFirstKindChainOfLength p k` means: 0 < k, terms 0..k-1 of q -> 2q+1 started at p are prime, and term k is not prime. The second kind is the same with q -> 2q-1.
The natural-number truncation in `2q-1` never matters here: every prime term is at least 2, and term k is computed from a prime term.
There is no backward-maximality condition, so p does not have to be the first term of a maximal chain. The docstring states the same forward definition.

## Formalization check
I found no flaw. For k >= 2, the first-kind set contains only primes p with 2p+1 prime, so the statement implies that there are infinitely many Sophie Germain primes, which is open. For the second kind it implies infinitely many primes p with 2p-1 prime, which is also open. So the statements are neither trivial nor false for an obvious reason. They match Jones's conjecture in arXiv:1104.1579.

## Partial result: the case k = 1, checked in Lean (draft; it does not prove the target)
- First kind: take a prime p > 3 with p = 1 mod 3. Mathlib's `Nat.exists_prime_gt_modEq_one` gives such primes, with no need for Dirichlet's theorem. Then 3 divides 2p+1 and 2p+1 > 3, so p starts a chain of exact length 1.
- Second kind: take a prime p > 3 with p = 2 mod 3 (Dirichlet, `Nat.forall_exists_prime_gt_and_eq_mod`). Then 3 divides 2p-1 and 2p-1 > 3.
Lean file: work/q10/lean/Arxiv_1104_1579_CunninghamChain/k1.lean (`Swarm.firstKind_one`, `Swarm.secondKind_one`). It compiles in probe mode with no sorry. It was not submitted, because it does not prove the full target.

## Prior art
- prior.py: GitHub searches failed on a rate limit, and Zenodo, Palomar and the citation search are blocked on this machine, so none of them was searched. The only tracker hit was the file itself.
- fc-main history: PRs #4765 and #4770 added the formalization. Issue 4755 only asks for the formalization; it does not settle anything.
- Web search, one query (I saw extracts only): sources from 2026 still call infinitely many Cunningham chains of every length a conjecture. Jones proves the polynomial analogue only.

## Remaining
k >= 2 needs infinitely many Sophie Germain primes (or the second-kind analogue), which is out of reach. The remaining case would follow from Dickson's conjecture or Schinzel's Hypothesis H, together with an extra congruence condition to make term k composite.
