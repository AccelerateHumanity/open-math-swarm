# Problem 29 of "On complex symmetric weighted shifts": yes

**Source.** C. Benhida, P. Budzyński, *On complex symmetric weighted shifts*, arXiv:2411.17664v1,
Linear Algebra Appl. 708 (2025), 217-235, Problem 29.

**Verdict.** Affirmative, with a complete proof. Statement and proof are formalised in
`solution.lean` (accepted by the checker, id `own_arXiv_2411_17664_Problem_29_67517155`; axioms
propext, Classical.choice, Quot.sound).

## Statement

Indices start at 0 here. `W e_n = w_n e_{n+1}` on `ℓ²(ℕ)` with maximal domain; `C` is a conjugation
(antilinear, `C² = I`, `⟨Cf, Cg⟩ = ⟨g, f⟩`); `W` is `C`-symmetric, i.e. `W ⊆ C W* C`.

**Theorem.** If `W` is `C`-symmetric and `C e_n ∈ D(W)` for all `n`, then `W` is an orthogonal sum of
truncated weighted shifts `J_μ` on `ℂ^{m+1}` with weights `μ_0, …, μ_{m-1}` (zero weights allowed)
satisfying `|μ_k| = |μ_{m-1-k}|`. The sum is obtained by relabelling the standard basis.

This is the conclusion of Theorem 28 of the paper, proved there when `C E ⊆ D(W^n)` for all `n`.

## The short reason

If `C e_k ∈ D(W)`, then `W C e_k = C W* e_k = w_{k-1} C e_{k-1}` (and `0` for `k = 0`). So `W` maps
each `C e_k` to a multiple of another vector of `C E`, and by induction `C E ⊆ D(W^n)` for every `n`:
the stronger hypothesis of Theorem 28 is automatic. The proof below does not use Theorem 28 (or
Lemmas 25, 26); it is self-contained.

## Proof

**1. Relations.** Let `v_k = C e_k`, an orthonormal family, and `a_{jk} = ⟨e_j, v_k⟩`, the `j`-th
coordinate of `v_k`. Then:

- `a_{jk} = a_{kj}`, because `⟨e_j, C e_k⟩ = ⟨C C e_j, C e_k⟩ = ⟨e_k, C e_j⟩`.
- Every row has a nonzero entry, because `v_j ≠ 0` and `a` is symmetric.
- `W v_{k+1} = C W* e_{k+1} = C(conj(w_k) e_k) = w_k v_k`. Comparing coordinates `j+1` and `0`:
  (R1) `w_j a_{j,k+1} = w_k a_{j+1,k}`, and (R0) `w_k a_{0,k} = 0`.
- Since `e_k ∈ D(W)`, also `v_k ∈ D(W*)` and `W* v_k = C W e_k = conj(w_k) v_{k+1}`. Coordinate `j`:
  (R2) `conj(w_j) a_{j+1,k} = conj(w_k) a_{j,k+1}`.

**2. Step.** If `a_{j+1,k} ≠ 0`, then `|w_j| = |w_k|`, and if moreover `w_k ≠ 0` then
`a_{j,k+1} ≠ 0`. Indeed `|w_j|²|a_{j+1,k}| = |w_j||w_k||a_{j,k+1}| = |w_k|²|a_{j+1,k}|` by (R2) and
(R1); the second claim is (R1). By symmetry, `a_{j,k+1} ≠ 0` gives `|w_j| = |w_k|`, and
`a_{j+1,k} ≠ 0` if `w_j ≠ 0`.

**3. Blocks.** Call `s` a start if `s = 0` or `w_{s-1} = 0`. Every `k` can be written `k = s' + L`
with `s'` a start and `w_{s'}, …, w_{k-1} ≠ 0`. Let `s` be a start and `a_{s,k} ≠ 0`.

- `w_k = 0`, by (R0) if `s = 0` and by step 2 if `s ≥ 1`. So `k` is the end of the block of `s'`.
- Induction on `d ≤ L` with step 2 gives `a_{s+d, k-d} ≠ 0` and `|w_{s+d}| = |w_{k-1-d}| ≠ 0` for
  `d < L`.
- For `d = L`, `a_{s+L, s'} ≠ 0`; as `s'` is a start and `a` is symmetric, `w_{s+L} = 0`.

Hence every block is finite (so infinitely many weights vanish), and the block of `s` has exactly the
length `L` of the block of `s'`. If the *word* of a block is its list of moduli of nonzero weights,
then: **`a_{s,k} ≠ 0` with `s` a start implies that `k` is the end of a block whose word is the
reverse of the word of the block of `s`.**

**4. Counting.** For a word `l` let `Cls(l)` be the set of starts of blocks with word `l`, and let
`l^r` be the reversed word. Claim: `Cls(l)` and `Cls(l^r)` are equipotent. Let `k` be the end of a
block with word `l^r` and `a_{jk} ≠ 0`. Then `j` is a start: otherwise `w_{j-1} ≠ 0`, while step 2
gives `|w_{j-1}| = |w_k| = 0`. By step 3, `j ∈ Cls(l)`. So if `Cls(l)` is finite, the vectors `v_k`,
`k` an end of a block with word `l^r`, form an orthonormal family in `span{e_j : j ∈ Cls(l)}`, and
`|Cls(l^r)| ≤ |Cls(l)| < ∞`. Exchanging `l` and `l^r` gives equality when one of them is finite;
otherwise both are countably infinite.

**5. Assembly.** Fix a linear order on words (lexicographic). Step 4 gives a bijection `τ` of the set
of starts such that the word of `τ(s)` is the reverse of the word of `s`. Use these summands:

- each block whose word equals its reverse;
- for each start `s` whose word is smaller than its reverse, the block of `s` followed by the block
  of `τ(s)`: weights `(w_s, …, w_{s+L-1}, 0, w_{τ(s)}, …, w_{τ(s)+L-1})` on `ℂ^{2L+2}`.

Each block is used exactly once, and the moduli of the weights of each summand are symmetric. All
weights that leave a summand vanish, so `W` acts coordinatewise as the sum of the truncated shifts.
Its domain is `{f : Σ_n |w_n f_n|² < ∞} = {f : Σ_i ‖J_i f_i‖² < ∞}`, the domain of the orthogonal
sum. ∎

## Remarks

- The hypotheses are satisfiable: for `w = 0` take coordinatewise complex conjugation; Example 12 of
  the paper gives unbounded examples.
- The argument uses `C E ⊆ D(W)` essentially, in (R1) and (R0). It says nothing about Problems 21
  and 24, where this hypothesis is dropped.
- The formal statement gives slightly more than asked: the unitary identification only relabels the
  basis vectors.

## Prior art and what was not searched

- The sequel arXiv:2503.10583 does not settle the problem. arXiv:2507.01847 (Arlinskii, Schmüdgen)
  does not mention weighted shifts.
- The public repository facebookresearch/atlas-lean has a file `PalindromicWeightedShifts.lean` on
  finite nilpotent weighted shifts without zero weights. That is a finite-dimensional statement and
  does not cover this problem.
- Web and GitHub searches (by arXiv number and by content) found no solution. Zenodo, the Palomar
  registry and the Semantic Scholar citation list could not be opened. Since the short reason
  above is brief, it may have been noticed elsewhere.
