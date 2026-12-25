# Finite joint range of r_f and r_{-f} does not force a single frequency

**Source.** C. Garzón, J. Madrid, *On the frequency function of periodic quasianalytic and
non-quasianalytic functions*, arXiv:2610.24953v1; the underlying conjecture is in S. Steinerberger,
*A rigidity phenomenon for the Hardy–Littlewood maximal function*, arXiv:1410.0588 (remark after Theorem 2).

**Notation.** `A_r f(x) = (1/2r)∫_{x-r}^{x+r} f` for r>0, `A_0 f = f`,
`r_f(x) = inf{r>=0 : A_r f(x) = sup_{s>=0} A_s f(x)}`, `R(f)` = range of `r_f`.

**Question (catalogue label q:holder).** If f is periodic of class C^α and R(f) ∪ R(-f) is finite,
must f(x) = a + b sin(cx+d)?

*On the wording.* The printed v1 of arXiv:2610.24953 contains no numbered question with this text; the wording comes
from the catalogue. The mathematical content is explicit in arXiv:1410.0588: after Theorem 2 (constant 2, f in C^α)
the author writes that it is not known whether the statement remains true if 2 is replaced by a larger
integer, "but conjecture that it does". The version with R(f) alone is already refuted by Theorem 1.6(2) of
arXiv:2610.24953 (smooth f, |R(f)|=2). Known positive cases: |R(f) ∪ R(-f)| <= 2 (Steinerberger), and f quasianalytic.

**Answer: no**, for every α in (0,1], with a Lipschitz example (accepted Lean proof, `solution.lean`), and also with
a C^∞ example (Section 5, written proof only). The joint range of the example has exactly 4 elements (Section 4, written
proof only). **Whether |R(f) ∪ R(-f)| = 3 is possible remains open.**

## 1. The example

φ = 1/10, ε = 1/100, L = π+φ, P = 2L, s = sin(φ-ε)/ε (so 1 < s < 9). Let f be odd, P-periodic, with

    f(z) = -s z            for |z| <= ε,
    f(z) = sin(z-φ)        for ε <= z <= P-ε.

This is consistent: sin((P-z)-φ) = -sin(z-φ), and the pieces agree at ε. f is Lipschitz (constant 9), hence C^α
for all α in (0,1]. It has a corner at ε (one-sided derivatives -s < 0 < cos(φ-ε)), so it is not a + b sin(cx+d).

This is the function of Theorem 1.5 of arXiv:2610.24953 (other φ) with its jump replaced by a linear arc.

Since f is odd, A_r f(-x) = -A_r f(x), so r_{-f}(x) = r_f(-x) and **R(-f) = R(f)**. It remains to study, for
y in [0,L], the maximal radii (giving r_f(y)) and the minimal radii (giving r_f(-y)) of r -> A_r f(y).

Let G(x) = ∫_0^x f: G is even and P-periodic, and S(y,r) := 2r A_r f(y) = G(y+r) - G(y-r).

## 2. Region formulas

Let 0<y<L, 0<r<P. If no endpoint y±r is within ε of PZ, then r is in one of three regions, where

    (a) r < y-ε:            S = 2 sin(y-φ) sin r
    (b) y+ε < r < P-y-ε:    S = 2 sin y sin(r-φ)
    (c) r > P-y+ε:          S = 2 sin(y-φ) sin(r-2φ).

So A_r f(y) = c_j(y) K_j(r), K_j(r) = sin(r-jφ)/r, j=0,1,2. If c_j(y) is not 0 (true for y not in {φ,π}), a local extremum
r satisfies r cos(r-jφ) = sin(r-jφ), i.e. **r - arctan r = jφ + kπ** for an integer k. As r - arctan r is strictly
increasing on r>0, these equations have finitely many solutions in (0,P); call their set Crit.

Write M(y) = sup_r A_r f(y), m(y) = inf_r A_r f(y). M > 0 > m for 0<y<L:

* 0<y<=φ: A_{π/2+φ} = sin y/(π/2+φ) > 0 and A_{3π/2+φ} = -sin y/(3π/2+φ) < 0 (region b).
* φ<y<L: f(y) = sin(y-φ) > 0. If y<π-ε, put u=L-y; r = L+u/2 is in region (b) with sin y>0, sin(r-φ) = -sin(u/2) < 0.
  If y>=π-ε, r=3π/2+2φ is in region (c) and A_r = -sin(y-φ)/r < 0.

An extremal radius with nonzero value and mean zero f is < P: S(y,r+P)=S(y,r), S(y,P)=0, so passing from r to r-P increases |A_r|.

## 3. Radii with an endpoint in an arc

These are r with |r-y| <= ε (*first kind*) or |r-(P-y)| <= ε (*second kind*). **Claim:** for 0<y<L, no such r>0 is maximal; and
if such r>0 is minimal, then r=0 is minimal too (so the infimum of minimal radii is 0). For y=φ no such r is minimal.

**3.1. y in [π-ε,L), both kinds.** Put u=L-y, r=L+w; then |w| <= u+ε, S = G(w-u) - G(w+u), and |f| <= 0.13 on
|z| <= 0.23, so |A_r| <= 0.13·2u/(2·3) = (13/300)u. But M >= f(y) = sin u >= u/2 and
m <= A_{3π/2+2φ} = -sin u/(3π/2+2φ) <= -u/10. So r is neither maximal nor minimal.

**3.2. y in (0,φ], second kind.** With r=P-y+t, S = G(t)-G(2y-t) = G(-t) - G(2y-t), so |S| <= 0.13·2y and, as r>=6, |A_r| <= (13/600)y.
But M >= sin y/(π/2+φ) >= y/4 and m <= -sin y/(3π/2+φ) <= -y/10.

**3.3. Maximal, first kind, 0<y<π-ε.** If y+r <= φ, then S = ∫_{|r-y|}^{r+y} f <= 0 since f<=0 on [0,φ]; but M>0. If y+r>φ, then on
J = [max(y-ε, φ-y), y+ε] (which contains r, lies in (0,∞), and has positive length) one has y+ρ in [ε,P-ε], y-ρ in [-ε,ε], so
∂_ρ S(y,ρ) = f(y+ρ)+f(y-ρ) = sin(y+ρ-φ) + s(ρ-y), strictly increasing because s>1. So ρ -> S(y,ρ) is strictly convex on J. If r were maximal,
S(y,ρ) <= 2ρM for all ρ>0 with equality at r, so 2M is the derivative of S at r and strict convexity gives S(y,ρ) > 2ρM for the other ρ in J: contradiction.

**3.4. Maximal, second kind, φ<y<π-ε.** r=P-y+t, |t|<=ε, S = -(G(2y-t)-G(t)). On [-ε,P-ε] we have f(z) >= sin(z-φ) (on [0,ε]: -sz >= -sin(φ-ε) >= -sin(φ-z);
on [-ε,0]: f >= 0 > sin(z-φ)). So G(2y-t)-G(t) >= ∫_t^{2y-t} sin(z-φ)dz = 2 sin(y-φ) sin(y-t) >= 0. Thus A_r <= 0 < M.

**3.5. Minimal, first kind, 0<y<π-ε.**
* y<ε: on [-ε,3ε], f(z) >= -sz, and [y-r,y+r] is contained there, so A_r f(y) >= -sy = f(y): r=0 is minimal too.
* y>=ε: [y-r,y+r] lies in [-ε,P-ε], so by 3.4's inequality A_r f(y) >= sin(y-φ) sin(r)/r. If y<φ this is > sin(y-φ) = f(y), so r is not minimal.
  If y>=φ it is >= 0 > m (r <= y+ε <= π).

**3.6. Minimal, second kind, φ<y<π-ε.** For |ρ-(P-y)| <= ε, ∂_ρ S = -s(y+ρ-P) - sin(ρ-y-φ), strictly decreasing as s>1. S is strictly concave there and,
as in 3.3, r is not minimal. ∎

**Conclusion.** For y in (0,L)\{φ,π}, r_f(±y) is in {0} ∪ Crit. By periodicity R(f) is contained in {0} ∪ Crit ∪ r_f({0,±φ,±π,±L}), a finite set, and
R(-f)=R(f). So f is a counterexample. ∎

## 4. The joint range has exactly four elements

Let ρ1, σ1, σ2 be the solutions of r - arctan r = φ, π+φ, π+2φ. Numerically 0.73166, 4.59825, 4.70287.
**R(f) = R(-f) = {0, ρ1, σ1, σ2}.**

Critical radii of K_j in (0,P): j=0: only the solution 4.493.. of tan r = r; j=1: ρ1 and σ1 (k=2 would need r > P); j=2: 0.97.. (k=0) and σ2.
K_j(r) = cos(r-jφ) there: positive for k=0, negative for k=1.

* Region (a) needs r<y<L<4.49: no critical radius.
* Region (c) with 0<y<φ needs r>P-φ>6.3: none. With φ<y<L it needs r>L>0.97..: only σ2, with a negative value: possible only for the minimum.
* Region (b) with y in [π-ε,L) has |r-L| <= u, so 3.1 excludes it. With y<π-ε, sin y>0: ρ1 only for the maximum, σ1 only for the minimum.
* The special points: y=φ: (a),(c) vanish and f(φ)=0, M>0>m, arcs are excluded by Section 3, so r_f(φ)=ρ1 and r_f(-φ)=σ1. y=π is covered by 3.1 and region (c).
  y=0, L: f is odd about these points, all averages vanish, r_f=0.

So R(f) is contained in the four values. ρ1 and σ1 are attained at ±φ. For y in [π-ε,L): the minimum is not at r=0 (f(y)>0), so it is at σ2; the maximum can only be
at r=0. All four occur, and they are distinct since r - arctan r is injective. ∎

(This section is not part of the Lean file, which proves finiteness.)

## 5. A C^∞ example

Let θ_η be smooth, even, convex, θ_η(t)=|t| for |t|>=η, and M_η(a,b) = (a+b+θ_η(a-b))/2. Then max <= M_η <= max+η/2, M_η=max if |a-b|>=η, and M_η is convex and
nondecreasing in each variable. On [0,φ] the f above is max(-sz, sin(z-φ)). Let f_η be the odd P-periodic function equal to M_η(-sz, sin(z-φ)) on [0,φ] and f on [φ,L].
For small η>0 it is C^∞ (it is -sz near 0 and changes f only within some δ=δ(η) of ±ε mod P, δ -> 0), sup|f_η-f| <= η/2,
and it is not a single frequency (linear, nonconstant, near 0). Put ε'=ε+δ. **For small η, R(f_η) ∪ R(-f_η) is finite.** Section 2 holds with ε' for ε. In Section 3 (with ε', the split at π-ε kept):

* 3.1, 3.2 have room in the constants and persist. 3.4 and the case y>=ε' of 3.5 use only f_η >= sin(z-φ) on [-ε',P-ε'], which holds.
* 3.5, y<ε': f_η is odd and convex on [0,φ], and y+r <= 3ε' < φ. For 0<=ρ<=r: f_η(y+ρ)+f_η(y-ρ) >= 2f_η(y): for ρ<=y by convexity; for ρ>y the left side is
  f_η(ρ+y)-f_η(ρ-y) >= f_η(2y)-f_η(0) >= 2f_η(y), as increments of a convex function increase and f_η(0)=0. So A_r f_η(y) >= f_η(y).
* 3.3 with y+r<=φ: f_η<=0 on [0,φ] for small η, same argument. 3.3 with y+r>=φ and 3.6: for f, Section 3 shows that the continuous function
  M(y)-A_r f(y), resp. A_r f(y)-m(y), is positive on the compact set {y<=π-ε, |r-y|<=ε, y+r>=φ}, resp. {φ<=y<=π-ε, |r-(P-y)|<=ε}
  (y=π-ε by 3.1; y=φ in the second set by 3.2). By compactness it is >= c > 0 on the same sets with ε replaced by ε', for ε' close to ε. Replacing f by f_η changes all averages, M and m by at most
  η/2, so for η<c no such r is extremal for f_η. ∎

## 6. Verification

* `solution.lean`: accepted by the project's checker, axioms propext, Classical.choice, Quot.sound only. `Statement` says: there is α in (0,1] such that every periodic f
  with a global Hölder bound of exponent α and with range(r_f) ∪ range(r_{-f}) finite is a+b sin(cx+d). The theorem is `¬ Statement`: rigidity fails for **every** α in (0,1].
* `check_radii.py`: with the exact primitive, the maximal radii on a grid of about 1800 centres are 0, 0.732, 4.598, 4.703, as predicted.
* `check_smooth.py`: the same four values (grid accuracy) for the smooth variant with η=0.004.

## 7. What remains uncertain

* Exactly three joint radii: not settled here. In this family the number is 4.
* Prior art: GitHub, the project's tracker copies, a local arXiv copy and web search gave no earlier solution. The nearest hit
  (1337isnot1337/solved-conjectures, issue 1092 and PR 1093) refutes a different, one-sided delay-equation conjecture and says it leaves the
  finite-radius conjecture untouched. Zenodo, Semantic Scholar (citations) and the Palomar registry could not be reached.

## References

1. C. Garzón, J. Madrid, arXiv:2610.24953v1 (2026).
2. S. Steinerberger, arXiv:1410.0588v3; Studia Math. 229 (2015).
