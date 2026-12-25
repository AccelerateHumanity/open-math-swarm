# Problem 44 of arXiv:2611.21947: the infimum defining the projective Banach-Mazur distance is not always attained

**Source.** M. Lassak, S. J. Szarek, *Banach-Mazur distance and related methods of comparing convex bodies*,
arXiv:2611.21947v1, Section 9.3, formulas (81), (82), Problem 44 (page 66).

**Statement.** C^n is the family of convex bodies of E^n (compact, convex, nonempty interior). E^n is identified with
{1} x R^n in R^{n+1}. For u in GL(n+1) with <u e_0, e_0> = 1 put Phi(x) = ux / <ux, e_0>. Then

  d_pi(C, D) = inf { lambda : Phi(D) ⊂ Psi(C) ⊂ h_lambda(Phi(D)) },   (82)

over projective Phi, Psi, defined on the whole body they are applied to, and homotheties h_lambda of positive ratio lambda.
The paper writes the condition Phi(D) ⊂ E^n; the same condition for Psi(C) is implicit in (82).
*Problem 44: for C, D in C^n, is the infimum in (82) always attained?*

**Verdict: no, in every dimension n >= 2.** (For n = 1 it is attained: segments are affinely equivalent, so ratio 1 occurs.)

## Counterexample

Let S(x) = x_1 + ... + x_n, 1 = (1,...,1), and

- D = conv(0, e_1, ..., e_n) = {x >= 0, S(x) <= 1}, a simplex,
- C = conv(0, e_1, ..., e_n, 1), which contains D and lies in {x >= 0, S(x) <= n}.

For n = 2 these are a triangle and the unit square.

**Theorem.** For n >= 2, d_pi(C, D) = 1, and no Phi, Psi, h_1 realize the value 1.

### Step 1: every admissible lambda is at least 1
Phi(D) is compact (Phi is continuous on D) and has more than one point (Phi is injective where defined), so its diameter d
is positive and finite. From Phi(D) ⊂ h_lambda(Phi(D)) we get d <= lambda d, so lambda >= 1.

### Step 2: ratios arbitrarily close to 1 are admissible
For g > 0 let Phi = id and Psi_g(x) = (1+g)x / (1 + g S(x)). It comes from u(t,x) = (t + g S(x), (1+g)x), which is invertible
and satisfies <u e_0, e_0> = 1. Its denominator is at least 1 on C.

- *D ⊂ Psi_g(C).* For y in D put x = y / (1 + g - g S(y)); the denominator is >= 1. Then x >= 0, and
  S(x) = S(y)/(1+g-gS(y)) <= 1 because (1+g)S(y) <= 1+g. So x is in D ⊂ C, and Psi_g(x) = y by substitution.
- *Psi_g(C) ⊂ lambda_g D, with lambda_g = n(1+g)/(1+ng) = 1 + (n-1)/(1+ng).* For x in C, Psi_g(x) >= 0 and
  S(Psi_g(x)) = (1+g)S(x)/(1+gS(x)), which is increasing in S(x) <= n, hence at most lambda_g.

So lambda_g is admissible with the homothety of center 0. As g tends to infinity lambda_g tends to 1, and d_pi(C,D) = 1.

### Step 3: the value 1 is not attained
The homothety of ratio 1 is the identity, so attainment would give Psi(C) = Phi(D).

*A projective map defined on a convex set K preserves and reflects open segments.* The denominator is affine and nonzero on
K, so it has constant sign there. For x = sa + tb (s, t > 0, s + t = 1) we have den(x) = s den(a) + t den(b) and
Phi(x) = (s den(a)/den(x)) Phi(a) + (t den(b)/den(x)) Phi(b), with positive coefficients of sum 1. Conversely, if
Phi(x) = s Phi(a) + t Phi(b) with x, a, b in K, then (1,x) = (s den(x)/den(a)) (1,a) + (t den(x)/den(b)) (1,b) by linearity
and invertibility of u. The coefficients are positive, and the first coordinate shows that their sum is 1.

Hence Phi^{-1} Psi : C -> D is a bijection that maps extreme points of C to extreme points of D. But D has at most n+1 extreme
points, while all n+2 generating points of C are extreme, each being the unique maximizer over them of a linear functional:
S for 1; -S for 0; and 2x_k - S for e_k (value 1 at e_k, 0 at 0, -1 at the other e_i, and 2 - n <= 0 at 1).
This is a contradiction. QED

## Remarks

- *Conventions.* If translations were also counted as homotheties of ratio 1, nothing changes: Phi(D) ⊂ Psi(C) ⊂ Phi(D) + v
  gives v = 0 by compactness (maximize <., v>). The normalization <u e_0, e_0> = 1 is satisfied by the maps in Step 2 and is
  not used in Steps 1 and 3, so the answer is the same without it.
- *Mechanism.* The projective group is not compact modulo affine maps. Here d_pi = 1 although the bodies are not
  projectively equivalent, so d_pi = 1 does not characterize projective equivalence.
- The brief suggested a square and a triangle. The argument above is the same idea, made uniform in n.

## Verification

- `solution.lean`: Lean 4 / Mathlib proof, accepted by the project's checker as a disproof
  (id `own_arXiv_2611_21947_Problem_44_ee619674`; axioms propext, Classical.choice, Quot.sound).
  `Swarm.not_attained` is the result for every n >= 2, and `Swarm.solution` is the negation of the statement.
  The formal statement assumes n >= 1: for n = 0 bodies are points and the question is degenerate.
- `verify.py`: exact rational check of the two inclusions of Step 2 at random points, for n = 2,...,6 and g = 1, 10, 1000.

## Prior art and what remains uncertain

No earlier solution was found by the project's lookup (GitHub and public trackers) or by web searches (extracts only).
Several GitHub queries were refused by rate limits, and Zenodo, the Palomar registry and Semantic Scholar could not be opened,
so novelty is not established. The construction is elementary. The mathematics itself has no open step.

## References

- M. Lassak, S. J. Szarek, arXiv:2611.21947v1.
