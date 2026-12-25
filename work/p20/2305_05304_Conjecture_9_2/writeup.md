# Conjecture 9.2 of arXiv:2305.05304 is false

**Source.** F. Illingworth, L. Michel, A. Scott, *The structure and density of k-product-free sets in the
free semigroup*, arXiv:2305.05304v2, Section 9, Conjecture 9.2 (posed there as a question).

**Statement.** Let F be the free semigroup on a finite alphabet A (in the paper it contains the empty word as
identity). For each δ > 0, is there some ε > 0 such that if S ⊂ F is product-free and d\*(S) > 1/2 − ε, then there
is an odd-occurrence set O_Γ (∅ ≠ Γ ⊂ A) with d\*(S \ O_Γ) < δ?

Here μ(S(n)) = |S ∩ Aⁿ|/|A|ⁿ, and d\*(S) is the limsup of the average of μ(S(n)) over n in an interval I, as both |I| and
min I tend to infinity.

**Verdict.** The answer is no for every alphabet with at least two letters. For every ε > 0 there is a product-free
S with d\*(S) > 1/2 − ε and d\*(S \ O_Γ) ≥ 1/4 − ε for *every* non-empty Γ. (For |A| = 1 the answer is yes: by the
theorem of Łuczak quoted in the paper, density > 2/5 forces S into the odd integers.)

## Construction

Let q = |A| ≥ 2, fix a ∈ A and m ≥ 1. For a word w let N(w) be the number of occurrences in w of a factor a^{2m}c with
c ≠ a (that is, of maximal runs of a of length ≥ 2m that are followed by another letter). Put

  S_m = { w : N(w) is odd, w does not begin with a^m, w does not end with a^m }.

The idea: the parity of the number of occurrences of a *rare* pattern is additive under concatenation except when an
occurrence straddles the cut. This is a rare event, and it can be removed at small cost.

### 1. S_m is product-free

Let x, y ∈ S_m. An occurrence of a^{2m}c in xy that lies neither in x nor in y straddles the cut. It cannot have its
whole a^{2m} in x, since x does not end with a^m. So x ends with a^i and y begins with a^{2m−i}, where 1 ≤ i < 2m,
and one of i, 2m − i is at least m, a contradiction. Hence N(xy) = N(x) + N(y) is even and xy ∉ S_m.

### 2. Cancellation

Let χ(w) = (−1)^{N(w)}, and for Γ ⊂ A let ψ_Γ(w) = (−1)^{number of letters of w in Γ}. Fix b ≠ a and put

  P = b a^{2m} b b,  P' = b a^{2m−1} b a b,

both of length ℓ = 2m + 3. They are anagrams, so ψ_Γ(P) = ψ_Γ(P'). For all words x, y we have
N(xPy) = N(xP'y) + 1: both blocks begin and end with b, so what happens in x (including a run closed by the first b)
and in y is the same for both. Inside, P has exactly one occurrence (a^{2m}b), and P' has none, because its inner
runs have lengths 2m − 1 and 1, both < 2m. Hence χ(xPy) = −χ(xP'y).

**Claim.** For all words x and all k, r ≥ 0: |Σ_{|v| = kℓ+r} χψ_Γ(xv)| ≤ (q^ℓ − 2)^k q^r.

Induct on k; k = 0 is trivial. Write v = uv' with |u| = ℓ. The terms u = P and u = P' cancel for each v'. Each of the
other q^ℓ − 2 values of u contributes at most (q^ℓ − 2)^{k−1}q^r by induction applied to the prefix xu. ∎

Therefore q^{−n} Σ_{|v|=n} χψ_Γ(v) → 0 for every Γ ⊂ A, including Γ = ∅ where ψ = 1.

### 3. Densities

The words of length n ≥ m that begin (respectively end) with a^m have density q^{−m}.

* With Γ = ∅: the density of {N odd} on layer n tends to 1/2, so liminf μ(S_m(n)) ≥ 1/2 − 2q^{−m}, and
  d\*(S_m) ≥ 1/2 − 2q^{−m}.
* For Γ ≠ ∅: the density on layer n of {N odd} \ O_Γ is the average of (1 − χ)(1 + ψ_Γ)/4, which is
  (1 + θ^n)/4 + o(1) with θ = 1 − 2|Γ|/q ∈ [−1, 1). The average of θ^n over long intervals tends to 0 (also when
  θ = −1), so d\*(S_m \ O_Γ) ≥ 1/4 − 2q^{−m}.

Letting m → ∞ shows that no ε works for any δ < 1/4. ∎

**Remark.** This does not contradict the exact theorem, since d\*(S_m) < 1/2 for each m. It also shows why making the
proof of the exact case quantitative cannot work: approximate homomorphisms F → Z/2, with small error at every cut,
need not be close to homomorphisms.

## Verification

* **Lean.** `solution.lean` contains the statement and `theorem solution : ¬ Statement`, using the alphabet `Bool` and
  δ = 1/16. The theorem `counterexample` in it covers every finite alphabet with at least two letters, with the
  convenient constant 1/16 instead of 1/4. The constant 1/4 is proved only in this text.
* **Computation.** `check.py` confirms product-freeness by brute force for (q, m) = (2,1), (2,2), (3,1), (3,2) up to
  lengths 16, 18, 10, 11. It computes the densities for q = 2 by a dynamic program that is itself compared with brute
  force. For m = 5 it gives density 0.469 for S_m, and 0.235 for S_m \ O_Γ for each of the three Γ.

## Prior art and what is uncertain

* The mathematics is complete. The uncertainty is about novelty only.
* Web searches found no counterexample. One automatic search summary said that the journal version (J. London Math.
  Soc. 2025, doi 10.1112/jlms.70046) "proves" the stability statement. Its supporting quotation is just the wording of
  Conjecture 9.2, and the statement is false by the above, so this is probably a misreading. The journal version could not be
  opened here (the Wiley page was seen only in search results, and the UCL repository copy was unreachable), so its Section 9
  should be compared by hand before publication.
* GitHub content search hit its rate limit; Zenodo, the Palomar registry and Semantic Scholar were unreachable.

## References

* F. Illingworth, L. Michel, A. Scott, arXiv:2305.05304v2 (read); journal version doi 10.1112/jlms.70046 (not read).
* I. Leader, S. Letzter, B. Narayanan, M. Walters, *Product-free sets in the free semigroup*, arXiv:1812.04749 (not
  read; cited through the paper above).
* T. Łuczak, result on sum-free sets of density > 2/5, cited as [Łuc95] in the paper above (not read).
