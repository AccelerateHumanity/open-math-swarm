# Barry, *Integer sequences from elliptic curves* (arXiv:2306.05025), Conjectures 2, 3, 4

Work folder: `/home/user/open-math-swarm/work/p18/2306_05025_Conjectures_2_3_4/`

## 1. The source, verbatim conventions

Paper: Paul Barry, *Integer sequences from elliptic curves*, arXiv:2306.05025v2 (14 pp.), §3.

Curve and point:

  E = E(a,b,c,d) : y² + a x y + b y = x³ + c x² + d x ,  discriminant ≠ 0,  P = (0,0) ∈ E.

Throughout b ≠ 0.  The paper puts

  A = a²b²(d+1)² − 2ab(2b⁴ + b²c(d+1) − (d+1)³) + b⁴(c² − 4(2d+1)) − 2b²c(d+1)² + (d+1)⁴,
  B = 2(a²b²(d+1) + ab(3(d+1)² − b²c) − 2(b⁴ + b²c(d+1) − (d+1)³)),
  C = a²b² + 6ab(d+1) − 2(b²c − 3(d+1)²),
  D = 2(ab + 2(d+1)),
  F = −(ab(d+1) + 2b⁴ − b²c + (d+1)²),
  G = 2(b⁴ − d − 1) − ab,
  R(x) = A x⁴ + B x³ + C x² + D x + 1,  S = √R ∈ ℚ(a,b,c,d)[[x]] with S(0) = 1,

  g(x) = 2b⁴x / ( S + F x² + G x − 1 ) = Σ_{n≥0} aₙ xⁿ.

(The denominator has zero constant term and x-coefficient D/2 + G = 2b⁴ ≠ 0, so g ∈ K[[x]] and
a₀ = 1.  The expansion begins 1, 1, 2, 2, … .)

**Hankel conventions of the paper** (p. 3, and this is the point where the brief that was handed
to me is wrong): hₙ = |a_{i+j}|_{0≤i,j≤n} is the **(n+1)×(n+1)** determinant, h₀ = a₀ = 1, and
h*ₙ = |ã_{i,j}|_{0≤i,j≤n} with ã_{i,j} = a_{i+j} for i < n and a_{i+j+1} for i = n.
Write Hₘ for the m×m Hankel determinant, so hₙ = H_{n+1}.
Normalised transform  h̃ₙ = hₙ / b^{n²−2n}.
(x_n , y_n) = nP.

* **Conjecture 2.**  h̃ₙ is a (b², abd − b²c + d²) Somos-4 sequence, i.e.
  h̃ₙ h̃_{n−4} = b² h̃_{n−1}h̃_{n−3} + (abd − b²c + d²) h̃²_{n−2}, and it coincides with the
  division-polynomial sequence of E.
* **Conjecture 3.**  xₙ = 0 for n = 0 and xₙ = −(1/b²)·h_{n−1}h_{n+1}/hₙ² otherwise;
  yₙ = 0 for n = 0 and yₙ = −(1/b³)·(h_{n−1}h_{n+1}/hₙ²)·( h*_{n+1}/h_{n+1} − h*ₙ/hₙ + d + 1 )
  otherwise.
* **Conjecture 4.**  g(x) = 1/(1 − α₀x − β₁x²/(1 − α₁x − β₂x²/(1 − α₂x − …))) with
  α₀ = 1, α₁ = −1, αₙ = b y_{n−1}/x_{n−1} − (d+1) for n ≥ 2, and β₁ = 1 (the paper writes
  "β_{n+1} = 1 if n = 0"), β_{n+1} = −b² xₙ for n ≥ 1.

## 2. Prior art (status check)

* **Conjecture 2 is already proved.**  Feihu Liu, Ying Wang, Zihao Zhang, *Hankel Transform and
  (α,β) Somos-4 Sequences*, arXiv:2608.08703v2 (16 Oct 2026): their Table in §1 lists
  "Barry, [11, Conjectures 2]" (|[11] = arXiv:2306.05025) as proved by their **Theorem 5.4**
  (the (b², abd−b²c+d²) Somos-4 property of Sₙ = b^{−n²+2n}hₙ, via the Wang–Zhang sufficient
  condition and the Sulanke–Xin quadratic transformation) and **Theorem 5.5**
  (Sₙ = ψ_{n+1}(P), n ≥ 0 — i.e. *the shifted* division-polynomial sequence at (0,0)).
  I read the full text of that paper (local copy of the arXiv source, §5, pp. 26–29).
  Their Theorem 5.5 leaves one point to the reader: ψ_m(P) ≠ 0 for all m ≥ 1, i.e. P is
  non-torsion; it is only verified for the specialisation (a,b,c,d) = (0,1,0,−1).
* Conjectures 3 and 4 do **not** appear in their table, and I found no other paper proving them.
* A previous agent swarm published a Lean **disproof of Conjecture 4 as literally printed**:
  lefttosolve2/open-math-agents PR #245636 (merged 2026-12-10), statement file in PR #106306.
  I read both files (fetched via `git fetch refs/pull/<n>/head`).  Their disproof uses
  (a,b,c,d) = (0,2,0,1), where the literal α₂ = b y₁/x₁ is 0/0 and β₂ = −b²x₁ = 0; it exploits
  exactly the index degeneracy described below.  They do not state or prove a corrected version.
* Hosts I could **not** open: zenodo.org, data.palomar-registry.org, api.semanticscholar.org
  (blocked), and the GitHub REST API for `lefttosolve2/open-math-agents` (403; I read the PRs by
  anonymous git fetch instead).

## 3. Results obtained here

Standing hypotheses: char 0, b ≠ 0, disc ≠ 0, and **P = (0,0) of infinite order** (this is
implicitly needed by all three conjectures: otherwise some nP = O and the sequences/fractions
terminate).  Note x(Q) = 0 on E only for Q = P = (0,0) or Q = −P = (0,−b), so x_n ≠ 0 for n ≥ 2.

### 3.1 Conjectures 3 and 4 as printed are false; both are off by one

*Conjecture 4* is ill-posed at its first non-trivial index: α₂ = b y₁/x₁ − (d+1) = 0/0 because
(x₁,y₁) = P = (0,0), and β₂ = −b²x₁ = 0, which would truncate the fraction after two levels.
(Already recorded in the Lean disproof cited above.)

*Conjecture 3* is false already in the paper's own running example E(2,5,4,9), at n = 1:
a₀,a₁,a₂ = 1,1,2 give h₀ = 1, h₁ = 1, h₂ = −71, and the printed right-hand side is
−(1/25)·h₀h₂/h₁² = 71/25, whereas x₁ = x(P) = 0.  In fact 71/25 = x(2P): the printed formula
with index n computes x_{n+1}, y_{n+1}.  (Verified symbolically for n = 1..6 on five curves.)

### 3.2 Corrected statements, proved

**Theorem A (corrected Conjecture 4).**  Let λₙ be the slope of the line joining P and nP
(the tangent at P when n = 1, so λ₁ = d/b), i.e. λₙ = yₙ/xₙ for n ≥ 2.  Put
αₙ = b λₙ − (d+1) for n ≥ 1 (so α₁ = −1, as in the paper), α₀ = 1, β₁ = 1 and
βₙ = −b² xₙ for n ≥ 2.  Then

  g(x) = 1/(1 − α₀x − β₁x²/(1 − α₁x − β₂x²/(1 − α₂x − …))),

with all tails power series with constant term 1.  Explicitly, writing

  u* = ab(d+1) − b²c + (d+1)²  ( = (C − D²/4)/2 = −F − 2b⁴ ),
  u_Q = u* − 2b² X,  p_Q(x) = 1 + (D/2)x + u_Q x²,  k_Q = D + 2(bλ_Q − (d+1)),

for Q = (X,Y) a multiple of P (λ_Q = Y/X, resp. d/b at Q = P), the n-th tail of the J-fraction
of g is

  gₙ = T(nP),  T(Q) = (2 + k_Q x) / ( p_Q(x) + S(x) ) = ( p_Q(x) − S(x) ) / ( x²(v_Q + w_Q x) ),
  v_Q = −2b²X,  w_Q = (D u_Q − B)/4 + b³(aX + 2Y + b).

**Theorem B (corrected Conjecture 3).**  For n ≥ 2,

  xₙ = −(1/b²)·h_{n−2}hₙ/h²_{n−1},
  yₙ = −(1/b³)·(h_{n−2}hₙ/h²_{n−1})·( h*ₙ/hₙ − h*_{n−1}/h_{n−1} + d + 1 ).

(The printed version is this one with n replaced by n+1 on the Hankel side.)

**Theorem C (Conjecture 2).**  h̃ₙ h̃_{n−4} = b² h̃_{n−1}h̃_{n−3} + (abd−b²c+d²) h̃²_{n−2} for
n ≥ 4 (the full range in which all indices are defined), and h̃ₙ = ψ_{n+1}(P), where ψ is the
division-polynomial sequence of E normalised by ψ₁ = 1, ψ₂ = (2y + ax + b)|_P = b.  So
Conjecture 2 is true as printed, with the caveat that the identification with the division
polynomials holds *after a shift of index by one* — visible already in the paper's own example,
where h̃ = 1, 5, −71, −13065, … and the printed division-polynomial sequence is
0, 1, −5, −71, 13065, … .  This theorem is Liu–Wang–Zhang's Theorems 5.4/5.5; the proof below is
independent and also supplies the missing non-vanishing input (as a hypothesis).

### 3.3 Proof of Theorem A

Everything rests on four polynomial identities on E.  Let Q = (X,Y) ∈ E with X ≠ 0 and
Q' = Q + P = (X',Y'), i.e. with λ = Y/X,

  X' = λ² + aλ − c − X,  Y' = −(λ+a)X' − b.

Write u = u_Q, p = p_Q, k = k_Q, α = bλ − (d+1), and u',p',k' for the same at Q'.

  (I)   p'(x)² − R(x) = −b²X' · x² (2 + k x)(2 + k' x),
  (II)  p(x) + p'(x) = (1 − αx)(2 + k x),
  (III) [used to see the two shapes of T agree]  2w² − (Du−B)w + (u²−A)v = 0 and
        (u²−A)·(−b²X') = w·w' , so that p² − R = x²(v + wx)(2 + kx) and w' = k·(−b²X').
  (IV)  x(Q+P)·x(Q)²·x(Q−P) = −b² x(Q) + (abd − b²c + d²).

(I)–(III) are identities in ℚ(a,b,c,d)[X,Y]/(Y² + aXY + bY − X³ − cX² − dX) and were verified by
exact symbolic reduction modulo the curve (`sym2.py`, `sym3.py`); (IV) likewise.  Each was
independently re-verified over 𝔽_p, p = 2⁶¹−1, on 200 random (curve, point) pairs
(`verifyFp.py`).  Note the discriminant computation that produces w:
(D u − B)² − 8(u² − A)v ≡ 16 b⁶ (aX + 2Y + b)² modulo the curve, which is why w is a *polynomial*
in X,Y (the two roots correspond to ±Y, and the branch needed is the one written above).

Since p_Q(0) = 1 and S(0) = 1, T(Q) = (2 + k_Q x)/(p_Q + S) is a well-defined element of K[[x]]
with T(Q)(0) = 1.  The two displayed shapes of T(Q) agree because
p² − R = x²(v + wx)(2 + kx) (third display of (III), which follows from
D²/4 + 2u − C = 2v — this is the definition of u* — together with the quadratic relation in (III)
and k = (u²−A)/w; consistency of k = (u²−A)/w with k = D + 2α is identity (II) at the level of
x-coefficients and was verified directly).

*Step.*  For Q a multiple of P with X ≠ 0, and Q' = Q + P with X' ≠ 0:

  1/T(Q) = 1 − α x − (−b²X') x² T(Q').

Indeed, with T(Q) = (2+kx)/(p+S) and T(Q') = (2+k'x)/(p'+S), the claim is equivalent, after
multiplying by (2+kx)(p'+S), to

  (p+S)(p'+S) = (1−αx)(2+kx)(p'+S) + b²X' x²(2+kx)(2+k'x).

Expanding the left side as p p' + R + (p+p')S, the S-linear parts agree exactly by (II), and the
remaining identity is (p+p')p' − p p' − R = ... i.e. p'² − R = −b²X' x²(2+kx)(2+k'x), which is (I).

*Base.*  At Q = P one has X = 0, λ₁ = d/b (implicit differentiation of the curve at (0,0) gives
y' = d/b), α = d − (d+1) = −1 and k_P = D − 2; identities (I) and (II) hold at Q = P as well
(checked symbolically after substituting X = Y = 0, λ = d/b, and over 𝔽_p).  Furthermore

  1 − x − x²·T(P) = 1/g,

an identity verified symbolically (expand with S² = R; `sym3.py`, line "C1").  This is the
n = 0 level of the fraction, giving α₀ = 1, β₁ = 1, g₁ = T(P).

By induction, gₙ = T(nP) for all n ≥ 1, with αₙ and β_{n+1} = −b²x_{n+1} as claimed.  The
hypothesis X ≠ 0 at every step is exactly nP ≠ ±P, guaranteed for n ≥ 2 because P is
non-torsion.  ∎

An end-to-end numerical check (`endtoend.py`): for six curves (2,5,4,9), (1,1,0,1), (0,3,−1,2),
(1,2,1,−1), (1,−1,3,2), (3,2,−2,5), the tails of g obtained by literally running the J-fraction
recursion with the claimed αₙ, βₙ coincide with T(nP) as power series, n = 1..5.

### 3.4 Proof of Theorems B and C

These now follow from classical Hankel/J-fraction theory (Jacobi; see e.g. Wall, *Analytic
Theory of Continued Fractions*, Ch. XI, or Krattenthaler, *Advanced determinant calculus*):
if f ∈ K[[x]], f(0) = 1, has J-fraction coefficients αₙ, βₙ with all tails power series with
constant term 1, then

  Hₘ(f) = Π_{j=1}^{m−1} β_j^{m−j},  hence  h_{n−2}hₙ/h²_{n−1} = H_{n−1}H_{n+1}/H_n² = βₙ,
  and  αₙ = h*ₙ/hₙ − h*_{n−1}/h_{n−1}  (the formula displayed in the paper itself).

With Theorem A: βₙ = −b²xₙ for n ≥ 2 gives the x-part of Theorem B, and
αₙ = b yₙ/xₙ − (d+1) gives yₙ = xₙ(αₙ + d + 1)/b, which is the y-part.  Also h₀ = H₁ = 1 and
h₁ = H₂ = β₁ = 1.

For Theorem C put τₙ := h̃_{n−1} (n ≥ 1).  Since the exponent n² − 2n has constant second
difference 2,

  τ_{n−1}τ_{n+1}/τ²ₙ = h̃_{n−2}h̃ₙ/h̃²_{n−1} = b^{−2}·h_{n−2}hₙ/h²_{n−1} = b^{−2}βₙ = −xₙ
  = x(P) − x(nP)  (n ≥ 2),

which is the defining recursion of the elliptic divisibility sequence / division polynomials at P,
and τ₁ = h̃₀ = 1 = ψ₁, τ₂ = h̃₁ = b·h₁ = b = ψ₂(P).  Hence τₙ = ψₙ(P), i.e. h̃ₙ = ψ_{n+1}(P),
by induction (using ψₙ(P) ≠ 0, i.e. P non-torsion).  Finally, with σ_m = h̃_{m−1}h̃_{m+1}/h̃²_m
= −x_{m+1}, the elementary identity

  h̃_{m+2}h̃_{m−2}/h̃²_m = σ_{m+1}σ²_m σ_{m−1} = x_{m+2}x²_{m+1}x_m

together with identity (IV) at Q = (m+1)P gives

  h̃_{m+2}h̃_{m−2} = h̃²_m(−b²x_{m+1} + abd − b²c + d²) = b² h̃_{m+1}h̃_{m−1} + (abd−b²c+d²) h̃²_m

for m ≥ 2, which is Conjecture 2's Somos-4 relation in its full range.  ∎

## 4. Verification code

All in the work folder, all exact (sympy rationals / 𝔽_p arithmetic):

* `check1.py` — series of g, Hankel and modified Hankel determinants, multiples nP; checks
  Somos-4 for h̃ (n = 4,5,6) and the *corrected* Conjecture 3 (x and y) for five curves.
* `jf.py` — computes the J-fraction coefficients from the Hankel determinants and matches them
  against b yₙ/xₙ − (d+1) and −b²xₙ, showing the one-step shift relative to the printed version.
* `tails3.py`, `fit.py` — the shape of the n-th tail; identification u_n = u* − 2b²xₙ,
  v_n = −2b²xₙ.
* `sym2.py`, `sym3.py` — the symbolic proofs of identities (I)–(IV) and of the base identity
  1 − x − x²T(P) = 1/g; all outputs are 0.
* `verifyFp.py` — independent verification of (I), (II), (IV) and the base case at P over
  𝔽_{2⁶¹−1} on 200 random instances: "ALL OK".
* `endtoend.py` — end-to-end check of Theorem A on six curves, n = 1..5.

## 5. What remains uncertain

* The proof of Theorem A is a chain of polynomial identities verified by computer algebra
  (sympy) and re-verified over a large prime field; they are short enough to be checked by hand
  but I did not expand them by hand.  No Lean formalisation of Theorems A/B/C was produced
  (the statement needs formal power series, square roots of power series, Hankel determinants and
  Mathlib's Weierstrass group law simultaneously); `draft.lean` contains the formal statement of
  the key algebraic identities (I), (II), (IV) only.
* The non-torsion hypothesis on P is needed and is *not* stated in the paper; for torsion P the
  conjectures are vacuous/false beyond the order of P.  Liu–Wang–Zhang leave the same point open
  in their Theorem 5.5.
* The classical Hankel ↔ J-fraction dictionary (Hₘ = Πβ^{...}, αₙ = h*ₙ/hₙ − h*_{n−1}/h_{n−1})
  is quoted, not reproved; the paper itself quotes it.

## 6. References

* P. Barry, *Integer sequences from elliptic curves*, arXiv:2306.05025v2 (2023).
* F. Liu, Y. Wang, Z. Zhang, *Hankel Transform and (α,β) Somos-4 Sequences*, arXiv:2608.08703v2
  (2026), Theorems 5.4 and 5.5 (= Barry's Conjecture 2).
* A. N. W. Hone, *Continued fractions and Hankel determinants from hyperelliptic curves*,
  Comm. Pure Appl. Math. 73 (2020) (arXiv:1907.05204) — the general framework.
* lefttosolve2/open-math-agents PR #245636 (Lean disproof of Conjecture 4 as literally printed),
  PR #106306 (its statement file).
