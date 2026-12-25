# arXiv:2309.14664, Conjecture 5.1 (Aliabadi et al., "Conditions for matchability in groups and field extensions II")

## Statement (as printed, v3, lines around Conjecture 5.1)
Let K ⊂ L be a field extension and A, B ⊂ L be K-subspaces of finite positive dimension. Assume that
for every a, b ∈ L and every nontrivial proper finite intermediate subfield K ⊂ M ⊊ L,
dim_K(aM ∩ A) + dim_K(bM ∩ B) ≤ [M:K] + 1.
Then for all (nonzero) K-subspaces S ⊂ A, T ⊂ B: dim_K⟨ST⟩ ≥ dim_K S + dim_K T − 1.

It is meant as the linear analogue of Proposition 2.3 (group version, from Kneser's theorem), whose
hypothesis is over *every* nontrivial finite subgroup H, including H = G when G is finite.

## Verdict: ill_posed (false as printed for a trivial, clearly unintended reason); corrected version true

### Counterexample (Lean-checked)
K = ℝ, L = ℂ, A = B = S = T = ℂ. Since [ℂ:ℝ] = 2 is prime there is no intermediate field M with
ℝ ⊊ M ⊊ ℂ, so the hypothesis is vacuous. But ⟨ST⟩ = ℂ has dimension 2 < 2 + 2 − 1 = 3.
(Any extension of prime degree p with A = B = S = T = L works: p < 2p − 1.)
Even adding M = K to the hypothesis does not help (it then reads 1 + 1 ≤ 2).

Lean: `solution.lean`, `theorem solution : ¬ Statement`, accepted by the checker
(id own_arXiv_2309_14664_Conjecture_5_1_3479d4ba, axioms propext, Classical.choice, Quot.sound).
Statement formalization: aM is `Submodule.map (LinearMap.mulLeft K a) M`, ⟨ST⟩ is `S * T`
(Mathlib's span of products), M ranges over intermediate fields with M ≠ ⊥, M ≠ ⊤, finite over K;
S, T nonzero; conclusion written as dim S + dim T ≤ dim⟨ST⟩ + 1.

### Corrected statement and proof (not formalized)
Corrected: require the hypothesis for every intermediate field K ⊊ M ⊆ L with [M:K] finite
(so M = L is included when [L:K] < ∞), exactly as in Proposition 2.3. Then the conclusion holds.

Tool: the linear Kneser theorem for arbitrary field extensions (Bachoc, Serra, Zémor,
"Revisiting Kneser's theorem for field extensions", Combinatorica 2018, arXiv:1510.01354; the
separable case is Hou–Leung–Xiang 2002): for nonzero finite-dimensional K-subspaces S, T of L,
with H = {x ∈ L : x⟨ST⟩ ⊆ ⟨ST⟩} (an intermediate field, finite over K since H·st ⊆ ⟨ST⟩),
dim⟨ST⟩ ≥ dim SH + dim TH − dim H. (Recalled from memory/abstract; we did not open the paper here.)

Proof. Suppose dim⟨ST⟩ ≤ dim S + dim T − 2. Let M = H be the stabilizer, m = [M:K].
If M = K, Kneser gives dim⟨ST⟩ ≥ dim S + dim T − 1, contradiction. So K ⊊ M, finite.
SM, TM are M-spaces; let x = dim_M SM, y = dim_M TM. Kneser: dim⟨ST⟩ ≥ (x + y − 1)m.
Pick s ∈ S∖0, t ∈ T∖0. S/(S ∩ sM) embeds into SM/sM, of K-dimension (x−1)m, so
dim S ≤ dim(A ∩ sM) + (x−1)m; similarly dim T ≤ dim(B ∩ tM) + (y−1)m. By the hypothesis
for M (with a = s, b = t), dim S + dim T ≤ m + 1 + (x+y−2)m = (x+y−1)m + 1 ≤ dim⟨ST⟩ + 1,
contradiction. ∎

## Uncertainties
- Journal version (Discuss. Math. Gen. Algebra Appl. 45 (2025)) not opened; it may word the
  hypothesis differently (e.g. include M = L).
- The Bachoc–Serra–Zémor theorem is used as recalled, not re-read; corrected-version proof not in Lean.
- Prior art: prior.py (GitHub partly rate-limited; Zenodo, Palomar, Semantic Scholar blocked) and
  web search found nothing treating Conjecture 5.1.
