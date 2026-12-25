# Conjecture 5 (Prasad and Ram), eq. (2.3) of arXiv:2605.01747: the printed version is false

**Source.** G. Bhatnagar and A. Prasad, *A bibasic double sum extension of a q-binomial theorem arising out of subspace enumeration*, arXiv:2605.01747v1, Section 2, Conjecture 5, eq. (2.3). The PDF pages 2, 4 and 5 were read directly.

## Statement as printed

Let q be a prime power, ω a primitive cube root of unity, and T ∈ M_{3m}(F_q).
- σ^T_{(m,m,m)} is the number of m-dimensional subspaces W ⊆ F_q^{3m} with W ⊕ TW ⊕ T²W = F_q^{3m}.
- Y^T_j, for j = (j1,j2,j3), is the number of flags W1 ⊆ W2 ⊆ W3 of T-invariant subspaces with dim W_i/W_{i-1} = j_i.
- g(j) = 2j2 + j3 if j2 + 2j3 ≡ 2 (mod 3), and g(j) = j2 + 2j3 otherwise.

The conjecture says that for every T,

  σ^T_{(m,m,m)} = q^{m²−m} Σ_{|j|=3m} q^{(1/3)(C(j1,2)+C(j2,2)+C(j3,2) − g(j))} Y^T_j ω^{j2+2j3}.

## Verdict: false as printed, very likely because the power of q in front is misprinted (ill_posed)

### Counterexample (holds for every q, m = 1)

Let T = J₃ be the nilpotent Jordan block on F_q³: Te1 = 0, Te2 = e1, Te3 = e2.

*Left side.* Take W = ⟨v⟩. Then W + TW + T²W = span(v, Tv, T²v). If v ∈ ker T² = ⟨e1,e2⟩, then T²v = 0 and the span has dimension at most 2. If v ∉ ker T², then v is a cyclic vector and v, Tv, T²v form a basis. So σ = #{v ∉ ker T²}/(q−1) = (q³−q²)/(q−1) = q².

*Flag counts.* Let U be a T-invariant subspace of dimension d. T restricted to U is nilpotent, so T^d U = 0. Hence U ⊆ ker T^d, which has dimension d, and therefore U = ker T^d. So the only invariant subspaces are 0 ⊂ ⟨e1⟩ ⊂ ⟨e1,e2⟩ ⊂ F_q³. For each j with |j| = 3 the flag is forced (W1 = ker T^{j1}, W2 = ker T^{j1+j2}, W3 = F_q³), so Y_j = 1 for all ten j.

*Right side.* Here m²−m = 0. The values of e(j) = (ΣC(j_i,2) − g(j))/3 and of ω^{j2+2j3} are:

| j | ΣC(j_i,2) | g | e | ω-power |
|---|---|---|---|---|
| (3,0,0) | 3 | 0 | 1 | 1 |
| (0,3,0) | 3 | 3 | 0 | 1 |
| (0,0,3) | 3 | 6 | −1 | 1 |
| (2,1,0) | 1 | 1 | 0 | ω |
| (2,0,1) | 1 | 1 | 0 | ω² |
| (1,2,0) | 1 | 4 | −1 | ω² |
| (0,2,1) | 1 | 4 | −1 | ω |
| (1,0,2) | 1 | 4 | −1 | ω |
| (0,1,2) | 1 | 4 | −1 | ω² |
| (1,1,1) | 0 | 3 | −1 | 1 |

So the right side is
q + 1 + q⁻¹ + (ω + ω²) + q⁻¹(1 + 2ω + 2ω²) = q + 1 + q⁻¹ − 1 − q⁻¹ = q.

Since q² ≠ q for every q ≥ 2, (2.3) fails for every prime power q.

A second example is T = diag(a,b,c) with distinct eigenvalues (q ≥ 3). Then σ = (q−1)², since the lines spanned by vectors with all coordinates nonzero are exactly the ones that work (Vandermonde). Also Y_j = 3!/(j1! j2! j3!), and the same table gives a right side of q − 2 + q⁻¹ = (q−1)²/q.

The paper's own remark (page 2) that ΣC(j_i,2) − g(j) is a non-negative multiple of 3 also fails at j = (1,1,1), where it equals −3. This is a second sign that the normalization is misprinted. It does not affect Conjecture 1 (scalar T), which the paper proves: there the right side is δ_{m,0}, and a power of q in front changes nothing.

### Computer check (independent brute force over F_p)

`check.py` counts subspaces in exact arithmetic in Q(ω).
- diag(0,1,2) over F_3: σ = 4. Printed right side = 4/3.
- J₃ over F_2: σ = 4, right side 2. Over F_3: σ = 9, right side 3.
- All 512 matrices in M_3(F_2): the printed formula fails for 412 of them. For the other 100, σ = 0 and the sum is 0. Whenever the sum is nonzero, σ / (bare sum) = 2.
- m = 2, q = 2: J₆ and 6 random matrices. Every time σ/(bare sum) = 8 = q³, while the printed prefactor is q² = 4.
- `check2.py` treats regular nilpotent T, where Y_j ≡ 1. The ratio σ/(bare sum) is 5 for (m,q) = (1,5), 27 = 3³ for (2,3) and 64 = 2⁶ for (3,2). Here σ = q^{m(3m−1)}.

### What the data suggest (not proved)

In every test the identity holds once q^{m²−m} is replaced by **q^{m(m+1)/2}**. That is: σ^T_{(m,m,m)} = q^{m(m+1)/2} Σ_j q^{e(j)} Y^T_j ω^{j2+2j3}. This corrected identity for all T is still open. It was checked only for m ≤ 2 (a few dozen matrices, q = 2), for regular nilpotent T with m ≤ 3, and for all T with m = 1 and q = 2. I do not claim it.

## Lean

`draft.lean` contains a compiling formal `Statement` (the printed conjecture, quantified over all finite fields, m, T and primitive cube roots ω ∈ ℂ) and `theorem solution : ¬ Statement` with `sorry`. The plan is the J₃, q = 2, m = 1 counterexample above. What remains to formalize: the classification of J₃-invariant subspaces, σ = 4, and evaluation of the ten-term sum.

## Prior art

prior.py found no tracker or GitHub entry for 2605.01747. Some of its GitHub queries were rate-limited, and Zenodo, Palomar and Semantic Scholar could not be reached. A web search turned up only the paper itself and Ram's earlier q-Whittaker papers (arXiv 2309.16607, 2309.06401, 2411.16485), which I saw only as extracts. Nothing found settles Conjecture 5 for general T.

## Files
- `check.py`, `check2.py`: brute-force verification.
- `draft.lean`: formal statement plus disproof skeleton.
