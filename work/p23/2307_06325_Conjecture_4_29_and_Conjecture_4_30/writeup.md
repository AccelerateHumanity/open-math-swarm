# Conjectures 4.29 and 4.30 of Fang–Fernando–Wu, "Reversed Dickson polynomials" (arXiv:2307.06325)

## Statement
E_n(1,x) is the reversed Dickson polynomial of the second kind: E_0 = E_1 = 1 and E_n = E_{n-1} - x E_{n-2} (paper, Section 4.1).
- Conjecture 4.29: x -> E_n(1,x) permutes F_5 if and only if n ≡ 2, 3, 15, 94 (mod 120).
- Conjecture 4.30: x -> E_n(1,x) permutes F_7 if and only if n ≡ 2, 3, 170 (mod 336).

The paper proves the "if" directions (Theorems 4.27, 4.28). We prove both directions for every n >= 0.

## Verdict: claimed_proof. Both conjectures are true, and the proof has been checked in Lean.

## Proof
Fix p in {5, 7}, put M = p(p^2-1) (120 or 336), and fix x in F_p. Let v_n = (E_n, E_{n+1}). Then v_{n+1} = T(v_n), where T(a,b) = (b, b - x a), and v_0 = (1,1).
1. Periodicity. Direct computation shows v_M = (1,1) = v_0 for each of the p values of x. This is Corollary 4.3 of the paper, here checked directly. Since T is a fixed map, induction gives v_{n+M} = v_n for all n, so E_n(1,x) = E_{n mod M}(1,x) for all n and x.
2. Finite check. For each r in [0, M), we test whether x -> E_r(1,x) is injective on F_p, which is the same as bijective because F_p is finite. The injective r are exactly {2,3,15,94} for p = 5 and {2,3,170} for p = 7.
3. Both statements follow, since n ≡ a (mod M) iff n mod M = a.

Python check: check.py, which also gives {2,3} for p = 11 and 13, in line with Conjecture 4.31.

## Lean
solution.lean was accepted by the checker (PASS id own_arXiv_2307_06325_Conjecture_4_29_and_Co_9dc0162b; axioms: propext, Classical.choice, Quot.sound).
- Statement: uses Function.Bijective on ZMod 5 and ZMod 7 and Nat.ModEq, for all n : ℕ.
- Proof: steps 1–2 use `decide +kernel` (kernel reduction, no native_decide). Step 1 checks F x M = (1,1); step 2 checks the injectivity equivalence for every r < M.

## Uncertainty / notes
- Prior-art search was incomplete. GitHub search hit rate limits, and Zenodo, Palomar and the citation search were blocked. Web search found only the paper and its journal version (Involve 18(2), 2025), which we did not read. That version might already settle these cases.
- The result is a finite computation once periodicity is known. The general Conjecture 4.31 (p > 7) remains open here.
