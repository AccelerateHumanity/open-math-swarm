# arXiv:2502.12712, Conjecture 5.4: the case of rank at most 2

Source: A. Geroldinger, W. Yan, Q. Zhong, *On conductor submonoids of factorial monoids*, arXiv:2502.12712 (v2), Conjecture 5.4.

## 0. Statement and verdict

**Conjecture 5.4.** Let F be a factorial monoid and H ⊂ F a conductor submonoid (H ≠ H^×, and H \ H^× is an s-ideal of F). If F_red is finitely generated, then c_mon(H) < ∞.

Write F = F^× × F(P) with P finite, s = |P|.

**What is proved here (verdict: partial).** The conjecture holds when s = |P| ≤ 2. In the general case it reduces to the "core case" (H_0 = {0} ∪ I ⊂ (ℕ_0^s,+), I upward closed), and we prove a criterion (Prop. 3 and Lemma 4) that settles every pair of factorizations except one "crossing" configuration. For s ≤ 2 that configuration is handled by a mixing lemma (Lemma 5). The general case s ≥ 3 stays open. The obstacle is that exactness is needed in coordinates without carriers (Section 6).

The brief is accurate. We add two points. The equal catenary degree c_eq is the only quantity left open, since the paper gives c_mon = sup{c_eq, c_adj} and c_adj ∈ {0,3} (Cor. 5.3.1). When s = 1, H_0 is finitely generated, so that case is easy.

## 1. Prior art

- `cloud/prior.py` (arXiv 2502.12712, with the phrases "conductor submonoid", "monotone catenary degree", "factorial monoid") found nothing.
- The GitHub issue search was rate-limited, so we got no answer there.
- Zenodo, Palomar and Semantic Scholar are blocked on this machine and were not searched.
- A web search found only the paper itself.

We did not read the cited works [11–14] (Foroutan; Foroutan–Geroldinger; Foroutan–Hassler). We saw only their titles in the paper's bibliography.

## 2. Reduction to the core case

By Lemma 3.4.3 of the paper, H_red is a conductor submonoid of F/H^×, so we may assume H^× = {1}. Put I := H \ {1}. It is an s-ideal of F, hence F^×-invariant, so I = F^× I_0 with I_0 = I ∩ F(P). Then H_0 = {1} ∪ I_0 is a conductor submonoid of F(P) ≅ ℕ_0^s. The paper also uses this in the proof of Thm 5.1.

The atoms of H are exactly the elements εu with ε ∈ F^× and u ∈ A(H_0).

**Claim.** c_eq(H) ≤ max(2, c_eq(H_0)).

Proof. Let z_1 = (ε_1u_1)…(ε_ku_k) and z_2 = (β_1v_1)…(β_kv_k) be two factorizations of the same element of H, and put ε = Πε_i = Πβ_i.

1. Moving units one atom at a time, (ε_1u_1)(ε_iu_i) → (ε_1ε_iu_1)(u_i), joins z_1 to z_1' = (εu_1)u_2…u_k. Each step has distance ≤ 2 and keeps the length. In the same way z_2 is joined to z_2'.
2. Let y_0, …, y_r be a chain in Z_k(u_1…u_k) of H_0 with steps ≤ N. Lift each y_i by attaching ε to one of its atoms.
3. Between consecutive lifts there are two cases.
   - If y_i and y_{i+1} share an atom w, first move ε onto w (one step of distance 2). The lifted step then has distance d(y_i, y_{i+1}) ≤ N.
   - If they share no atom, then N ≥ d(y_i, y_{i+1}) = k, and any two factorizations of length k are at distance ≤ k. ∎

Hence, by the paper's formula c_mon = sup{c_eq, c_adj} and Cor. 5.3.1:

c_mon(H) ≤ max(3, 2, c_eq(H_0)).

So the conjecture is equivalent to c_eq(H_0) < ∞ for all core monoids H_0.

## 3. Core case: coding factorizations by type counts

**Setup.**
- I ⊂ ℕ_0^s \ {0} is nonempty and upward closed, with minimal set Min(I) (finite).
- 2I := I + I and A := I \ 2I.
- T := max over g, h ∈ Min(I) and j of (g_j + h_j).
- π(u) := (min(u_j, T))_j.

**Fact 1.** u ∈ I ⟺ π(u) ∈ I, and u ∈ 2I ⟺ π(u) ∈ 2I.

This holds because I = Min(I) + ℕ^s and 2I = Min(I) + Min(I) + ℕ^s, with all generators in [0,T]^s.

**Types and carriers.**
- Θ := π(A) is the finite set of *types*.
- For τ ∈ Θ let S(τ) = {j : τ_j = T}. The atoms of type τ are exactly τ + e with e ∈ ℕ^s and supp e ⊆ S(τ). Adding to a coordinate in S(τ) does not change the type.
- For n ∈ ℕ^Θ let cover(n) = ∪_{n_τ>0} S(τ). A type τ with j ∈ S(τ) is a *j-carrier*.

**Valid codes.** For a ∈ ℕ^s and k ≥ 1, a code n ∈ ℕ^Θ is *valid* for (a,k) if:
- |n| = k,
- E(n) := a − Σ n_τ τ ≥ 0, and
- supp E(n) ⊆ cover(n).

For z ∈ Z_k(a), let n(z) be its vector of type counts.

**Lemma 2.**
- (i) n(z) is valid for every z ∈ Z_k(a).
- (ii) Every valid n is n(z) for some z.
- (iii) If n(z) = n(w), then z and w are joined in Z_k(a) by steps of distance ≤ 2.
- (iv) For valid n, n' there are z, z' with n(z) = n, n(z') = n' and d(z,z') ≤ |(n−n')^+| + s.

*Proof.*
- (i) Each atom u satisfies u ≥ π(u), and u_j > T forces j ∈ S(π(u)).
- (ii) Take the type vectors as "slots". For each j ∈ supp E, add E_j to coordinate j of one slot whose type covers j.
- (iii) Match the slots of z and w by type: z = (τ_l + e^l), w = (τ_l + f^l), with Σe^l = Σf^l. While these differ, some coordinate j has e^l_j > f^l_j and e^{l'}_j < f^{l'}_j. Both slots then cover j, so one unit of coordinate j can move from slot l to slot l'. That is a step of distance ≤ 2, and Σ_l‖e^l − f^l‖_1 drops by 2.
- (iv) Put c = min(n, n'). Use common slots for c, and |(n−n')^+| private slots on each side. For each coordinate j:
  - if a common slot covers j, put all of E_j (in z), resp. E'_j (in z'), on one fixed common slot σ_j;
  - otherwise E_j > 0 forces a private j-carrier of n, so put E_j there; likewise E'_j on the side of n'.
  
  The two factorizations then agree on all common slots except at most s of them (the σ_j). ∎

**Proposition 3.** Suppose there is L, depending only on I, such that any two valid codes for any (a,k) are joined by a chain of valid codes for (a,k) with steps |(Δn)^+| ≤ L. Then c_eq(H_0) ≤ max(2, L + s).

*Proof.* Realise each step of the code chain by Lemma 2(iv). Glue the realisations with the 2-chains of Lemma 2(iii). All factorizations in the chain have length k. ∎

## 4. Graver walk (any s)

Let M be the integer matrix with columns (τ,1) for τ ∈ Θ and (e_j,0) for j ∈ [s]. Then valid codes are exactly the points x = (n, E) of the fiber {x ∈ ℕ^{Θ⊔[s]} : Mx = (a,k)} with supp E ⊆ cover(n).

Let 𝒢 be the Graver basis of M: the ⊑-minimal nonzero elements of ker_ℤ M, where u ⊑ v means u_iv_i ≥ 0 and |u_i| ≤ |v_i|.
- 𝒢 is finite, by Dickson's lemma in each orthant.
- Every v ∈ ker_ℤ M is a conformal sum v = Σ g_i with g_i ⊑ v (subtract a ⊑-minimal g ⊑ v and induct).
- Put G := max_{g∈𝒢} ‖g‖_1.

If x' − x = Σ_{i≤r} g_i conformally, then every partial sum w_S = x + Σ_{i∈S} g_i satisfies min(x,x') ≤ w_S ≤ max(x,x'). In particular w_S lies in the same fiber.

For B ∈ ℕ let J_B(x) := {j : E_j(x) ≥ B}.

**Lemma 4.** Let x = (n,E) and x' = (n',E') be valid in the same fiber with J_B(x) ⊆ cover(n'). Then x and x' are joined by valid codes with steps of ℓ¹-size ≤ sBG.

*Proof.* Fix a conformal decomposition x' − x = Σ_{i≤r} g_i and sort the coordinates j ∈ [s] into three classes.

- **(a) E_j = E'_j = 0.** Then E_j(w_S) = 0 for every S.
- **(b) Common carrier:** some τ with n_τ, n'_τ > 0 has j ∈ S(τ). Then (w_S)_τ ≥ 1 for every S.
- **(c) Problem coordinates:** all other j. These split into two kinds.
  - (c0) j ∈ cover(n'). Pick an n'-carrier β of j. Since j has no common carrier, n_β = 0, so some g_{i(j)} has a positive β-entry.
  - (c1) j ∉ cover(n'). Then E'_j = 0, so E_j > 0, and E_j < B because J_B(x) ⊆ cover(n'). By conformality, at most E_j < B indices R(j) have a nonzero E_j-entry.

Let S_0 = {i(j) : j in (c0)} ∪ ⋃_{j in (c1)} R(j). Then |S_0| ≤ sB.

Every w_S with S ⊇ S_0 is valid:
- in case (c0), (w_S)_β ≥ 1;
- in case (c1), E_j(w_S) = E_j − E_j = 0;
- cases (a) and (b) hold for every S.

So the chain is: x → w_{S_0}, then add the remaining g_i one at a time until x' is reached. ∎

By symmetry the same conclusion holds if J_B(x') ⊆ cover(n). So the only case left open is the **crossing configuration**: some j ∈ J_B(x) \ cover(n') and some j' ∈ J_B(x') \ cover(n). Here j ≠ j', because j ∈ cover(n) and j' ∉ cover(n). If a valid m with cover(m) ⊇ J_B(x) ∪ J_B(x') exists, Lemma 4 applies to both pairs (x,m) and (x',m).

## 5. The mixing lemma for s = 2, and the theorem

**Rounding.** Let R be a multiset of N vectors in [0,T]^2 and 0 ≤ t ≤ N. Then there is A ⊆ R with |A| = t and ΣA ≤ (t/N)ΣR + 3T coordinatewise.

*Proof.* Take a vertex λ* of {λ ∈ [0,1]^N : Σλ = t, Σλ_i r_i = (t/N)ΣR}. It has at most 3 fractional coordinates, and these sum to an integer f. Set f of them to 1 and the rest to 0. ∎

**Lemma 5 (s = 2).** Let B = 24T and k ≥ 6. In the crossing configuration there is a valid m with cover(m) = {1,2}.

*Proof.* Say j = 1 and j' = 2.

1. n has no 2-carrier. Choose z with code n and put all of E_1 on one atom c. Every other atom of z equals its type, so it lies in [0,T]^2.
2. Symmetrically, choose z' with code n' and an atom c' carrying E'_2 ≥ B, where n' has no 1-carrier.
3. Let R = z \ {c} and R' = z' \ {c'}, so N = k − 1 ≥ 5. Put t = ⌊(N−1)/2⌋ and t' = N − 1 − t. Then t' ≥ t and t/N ≥ 1/3.
4. Take A ⊆ R and A' ⊆ R' by rounding.
5. Put ĉ = π(c), ĉ' = π(c') and ρ = a − ĉ − ĉ' − ΣA − ΣA'. We have ΣR = a − c, c_1 = T + E_1 and ĉ'_1 < T, so

   ρ_1 ≥ a_1/N + (t/N)(T + E_1) − 8T ≥ B/3 − 8T ≥ 0,

   and symmetrically ρ_2 ≥ 0.
6. Then ĉ + ρ_1e_1, ĉ' + ρ_2e_2, A, A' are k atoms (types are preserved) with sum a, and the code m of this factorization covers {1,2}. ∎

**Theorem.** If s ≤ 2, then c_eq(H_0) ≤ max(5, sBG + s) < ∞. Hence Conjecture 5.4 holds whenever |P| ≤ 2.

*Proof.*
- If k ≤ 5, any two factorizations are at distance ≤ 5.
- Otherwise take valid x, x'.
  - If J_B(x) ⊆ cover(n') or J_B(x') ⊆ cover(n), use Lemma 4.
  - Otherwise s = 2 and we are in the crossing configuration. Lemma 5 gives m, and Lemma 4 applies to (x,m) and to (x',m).
- Finish with Proposition 3 and Section 2. ∎

## 6. What remains for s ≥ 3

In the crossing configuration the mixing construction needs an exact match in the coordinates that m does not cover. Coordinates of small positive excess also cause trouble. Rounding cannot give exactness there.

A purely "type-count" model with arbitrary types has genuine counterexamples. For example, the only codes α + (k−1)γ and β + (k−1)δ lie at distance k − 1. So any proof must use upward closure of I.

One useful fact in that direction: the j-carrier profiles are exactly the atoms of the projected ideal I^{(j)} ⊂ ℕ^{s−1}. In particular every atom can be lowered to a j-carrier profile. We could not turn this into a proof.

## 7. Computations (sanity only)

The scripts are in this folder:
- `ceq.py`, `ceq3.py`: brute-force exact c_eq.
- `countmodel.py`, `cm.cpp`: count model, which gives lower bounds up to an additive s.

Results:
- Random ideals in ℕ^2 (generators with coordinates ≤ 3–5, elements up to 20–30) and in ℕ^3 (generators ≤ 3, elements ≤ 9–12) gave c_eq ≤ 2 in every case. The longer runs (`run2a.txt`, `run3a.txt`) print only values ≥ 3; nothing was printed while we watched.
- The paper's example (Cor. 5.3) gives 3 at (1,…,1) in ℕ^6, which checks the code.

## 8. Uncertainty

- The proof above was checked by hand only. It is not formalised.
- `draft.lean` states the core rank-2 case; the proof there is `sorry`.
- We rely on the paper for c_mon = sup{c_eq, c_adj}, Cor. 5.3.1 and Lemma 3.4.3.
- We could not check whether the case s = 2 appears elsewhere in the literature: the blocked sources and the cited works [11–14] were not read.
