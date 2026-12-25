# Two orthonormal bases E, R with H_E ∩ H_R = {0} (question in Remark 3.11 of "ℓ¹-Bounded Sets")

**Source.** C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536v1, Remark 3.11.

**Setting.** H is a separable infinite-dimensional complex Hilbert space. For an orthonormal basis E = (e_n),
H_E = {x ∈ H : Σ_n |⟨x,e_n⟩| < ∞}.

**Question.** The paper finds Riesz bases E, R with H_E ∩ H_R = {0} (Proposition 3.10) and asks whether orthonormal
bases with this property exist.

**Verdict.** Yes, in every such H. There is a short direct proof (below, checked in Lean). The answer also follows in
a few lines from a classical theorem of von Neumann (1929), so the result should be regarded as an easy consequence
of known theory. We found no text that makes this connection or answers the question explicitly.

## Direct proof

A unitary map carries orthonormal bases to orthonormal bases and preserves coefficients, so take H = L²(𝕋), 𝕋 = ℝ/ℤ,
with normalised Lebesgue measure μ. Let e_n(x) = e^{2πinx} (n ∈ ℤ, re-indexed by ℕ).

**Step 1: the function h.** Let D ⊂ 𝕋 be countable and dense. Since μ(D) = 0, there are open U_k ⊇ D with
μ(U_k) < 1/(k+1), k ≥ 0. Then ∩U_k is null. For x ∉ ∩U_k let N(x) = min{k : x ∉ U_k}; put N = 0 on ∩U_k. N is
measurable. Let W_n = U_0 ∩ … ∩ U_n. It is open, dense (it contains D), and N > n almost everywhere on W_n.
Choose c_n ∈ ℂ with |c_n| = 1 and Re c_n = 1/(n+1), and let h = c_{N(x)}. So |h| = 1.

**Step 2: if F, G are continuous and F = hG a.e., then G = 0.** Suppose G ≠ 0. Then {G ≠ 0} is a nonempty open set and
has positive measure, so it contains a point x with F(x) = h(x)G(x). Put n = N(x). At every point y where F = hG,

  Re(F(y) conj G(y)) = |G(y)|² / (N(y)+1).

Let S = {y : Re(F(y) conj G(y)) > |G(y)|²/(n+2)}. S is open, and x ∈ S because 1/(n+1) > 1/(n+2) and G(x) ≠ 0. As W_n is
open and dense, S ∩ W_n is open and nonempty, so it has positive measure. But for almost every y ∈ W_n we have
N(y) ≥ n+1, so Re(F conj G)(y) ≤ |G(y)|²/(n+2), i.e. y ∉ S. Contradiction.

**Step 3: conclusion.** Let E = (e_n) and R = (h e_n). Multiplication by h is unitary, so R is an orthonormal basis.
Let f ∈ H_E ∩ H_R. As |e_n| ≤ 1, the series Σ⟨f,e_n⟩e_n converges uniformly, so f = F a.e. with F continuous.
Since ⟨f, h e_n⟩ = ⟨h̄f, e_n⟩, likewise h̄f = G a.e. with G continuous. Then F = f = h h̄ f = hG a.e., so G = 0 by Step 2 and
f = hG = 0 a.e. ∎

**Variant (also valid over ℝ).** One can take h = ±1 measurable such that {h=1} and {h=−1} both meet every arc in positive
measure (such sets are standard). If F = hG a.e. and G(x) ≠ 0, then F/G is continuous near x and equals ±1 a.e., so it is
constant on an arc, contradicting the choice of h. With the real trigonometric basis this answers the same question in
real Hilbert spaces. This variant is not in the Lean file.

## Relation to a classical theorem

Theorem (von Neumann 1929, Satz 18; in this form Fillmore–Williams 1971, Theorem 3.6; both quoted here from ter Elst–Sauter,
arXiv:1504.07790, Theorems 1.1 and 3.3). *If 𝓡 is a nonclosed operator range in a separable Hilbert space, there is a
unitary U with U𝓡 ∩ 𝓡 = {0}.*

On L²(−1/2,1/2) let w(x) = |x|^{1/4} and 𝓡 = wL², the range of the bounded operator f ↦ wf. It contains every
bounded g, because 1/w ∈ L² gives g/w ∈ L². Hence 𝓡 is dense, and it is not closed since |x|^{−3/8} ∈ L² \ 𝓡.
For the Fourier basis E, H_E consists of bounded functions, so H_E ⊂ 𝓡. With R = UE we have H_R = U(H_E), so
H_E ∩ H_R ⊂ 𝓡 ∩ U𝓡 = {0}. The direct proof has the advantage of being elementary and giving R explicitly.

## Formal verification

`solution.lean` (Lean 4, Mathlib). `ellOneSpace` is H_E, orthonormal bases are Mathlib's `HilbertBasis ℕ ℂ H`, and
`Statement` says that every separable infinite-dimensional complex Hilbert space has bases E, R with
`ellOneSpace E ∩ ellOneSpace R = {0}`. `solution : Statement` follows the direct proof.

## What remains uncertain

Only priority. Web searches and some GitHub searches found no explicit earlier answer. Other GitHub queries were rate
limited; Zenodo, the Palomar registry and citation indexes could not be opened; the published journal version of the paper
was not seen. The works of von Neumann and of Fillmore–Williams were not opened; they are cited through
arXiv:1504.07790. The section on the classical theorem and the ±1 variant are not formalised.

## References

- C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536 (2023).
- A. F. M. ter Elst, M. Sauter, *Nonseparability and von Neumann's theorem for domains of unbounded operators*,
  arXiv:1504.07790 (2015).
- J. von Neumann (1929), Satz 18, cited there as [vN29].
- P. A. Fillmore, J. P. Williams, *On operator ranges*, Adv. Math. 7 (1971), 254–281, Theorem 3.6.
