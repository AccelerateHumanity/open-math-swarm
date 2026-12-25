# Arxiv/math.0703548/FarrellJonesConsequences.lean: status notes (unreviewed)

## Targets
1. `Arxiv.«math.0703548».projective_module_isStablyFree`: G torsion-free (∀ g, IsOfFinOrder g → g = 1). Every finite projective ℤ[G]-module M is `Module.IsStablyFree`, i.e. M × N is free for some finite free N. This is exactly the vanishing of the reduced K_0 of ℤ[G]. ℤ[G] has IBN through the augmentation, so there is no Eilenberg-swindle triviality. Open (Farrell–Jones consequence). No flaw found.
2. `Arxiv.«math.0703548».bass_conjecture_integral_domain`: R is a commutative domain (any characteristic), A*A = A over R[G], and orderOf g is not a unit in R. Then the sum of the coefficients of the diagonal entries on the class of g is 0. Note that g = 1 is excluded automatically, since orderOf 1 = 1 is a unit. This matches BLR08 Conjecture 0.6. No flaw found.

## Prior art checked
- The prior.py GitHub queries were rate-limited. Zenodo and Palomar are blocked on this machine: NOT SEARCHED.
- BLR08 text (local arXiv copy), lines 220–270. Known cases cited there: Bass (R = ℂ, G linear), Linnell Lemma 4.1 (|g| finite, R = ℤ), Eckmann (R = ℚ, cd_ℚ ≤ 2), Berrick–Chatterji–Mislin (Bost-conjecture groups, R = ℤ), and FJ groups.
- github.com/openai/math (cloned read-only, never built). Item 207 has the preprint "The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture" (Sep 24 2026). Its Lean development `lean/OAI/RingTheory/BassTrace/` (~24k lines, solution module `OAI.RingTheory.BassTrace.Main`) claims to prove the comparator statement `OAI.BassTrace.RightProjective.bassTraceModules_vanishing_and_support`: for every group G and every x in K_0(ℂ[G]) (right projective modules), the HS trace vanishes at every infinite-order class, with axioms propext, Quot.sound and Classical.choice. I did NOT compile or check it. I only read the challenge statement.
- arXiv 2611.04599 and 2612.02155: char-p Kaplansky counterexamples for torsion-free hyperbolic groups. Hyperbolic groups satisfy FJ, so these give no counterexample to either target. 2612.02155 says explicitly that it does not cover the OpenAI char-0 idempotent result.

## What the OpenAI result would give (if correct), with the elementary reduction
Infinite-order g, R a domain of characteristic 0: the coefficients of A lie in a finitely generated subring R0 ⊂ R. Frac(R0) is finitely generated over ℚ, so it embeds in ℂ. The trace coefficient commutes with this injective ring map, so complex Bass gives 0. This covers the char-0, infinite-order part only.

## Classical Frobenius facts (standard argument, checked by hand)
Let R be any commutative ring, A = A² an n×n matrix over R[G], and T(A) = Σ_c a_c [c] in R[conj classes].
(F) T(A) ≡ Φ(T(A)) mod pR, where Φ(Σ a_c[c]) = Σ a_c^p [c^p].
Proof: T(A) = T(A^p) is a sum over closed walks of length p. The rotation group ℤ/p acts on the walks. A free orbit has p members with equal weight and conjugate group elements, so it contributes a multiple of p. The fixed walks are the constant ones, and they contribute Σ_{i,g} (A_ii(g))^p [g^p] ≡ Φ(T(A)) mod p, because (x+y)^p ≡ x^p + y^p mod p.
Iterating (Φ is additive and multiplicative mod p) gives a_c ≡ Σ_{d ∈ supp, d^{p^k} ~ c} a_d^{p^k} mod p for every k.
Consequences:
 (a) Char p: if a_c ≠ 0, then c either has p'-order or has infinite order with c ~ c^{p^m} for some m ≥ 1 (pigeonhole on the finite support). So in characteristic p the formal statement holds at every finite-order g with p | ord g. It also holds at every infinite-order g that is not conjugate to any g^{p^m}, m ≥ 1.
 (b) Char 0, g of finite order with p | ord g: only a_g ∈ pR follows. This is weaker than 0.

## Remaining open core of the formal statement
 (i) Char p: infinite-order g with g ~ g^{p^m}, for groups not known to satisfy FJ.
 (ii) Char 0: finite-order g whose order is not a unit, for general domains other than ℤ (Linnell). (F) gives only a_g ∈ pR. The necklace-congruence extension that works over ℤ needs a Frobenius lift, and ramified rings such as ℤ[√p] admit none. I did not settle this case.
 (iii) Char 0, infinite order: reduces to the OpenAI complex Bass theorem, which is not independently verified.
Neither target was proved or disproved. No Lean file was submitted. The OpenAI Lean library cannot be imported by our checker.
