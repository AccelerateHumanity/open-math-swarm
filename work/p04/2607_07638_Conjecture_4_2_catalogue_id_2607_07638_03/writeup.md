# Proof of Sun's Conjecture 4.2 on the numbers S_3^(3)(n)

**Source.** Z.-W. Sun, *A new kind of numbers and related congruences*, arXiv:2607.07638v3, Conjecture 4.2 (p. 15), with definition (1.5) (p. 3).

**Statement.** Let a(n) = S_3^(3)(n) = sum over k1+k2+k3=n (ki >= 0) of (n!/(k1! k2! k3!))^3, so a = 1, 3, 27, 381, 6219, ...
1. (a(n+1)/a(n)), n >= 0, is strictly increasing with limit 27.
2. (a(n+1)^(1/(n+1)) / a(n)^(1/n)), n >= 1, is strictly decreasing with limit 1.

**Verdict.** True. Complete proof below, formalized in `solution.lean` and accepted by the checker (id `own_arXiv_2607_07638_Conjecture_4_2_48552f8d`; axioms propext, Classical.choice, Quot.sound).

## 1. Recurrence

As in (1.8) of the paper, a(n) = sum_k C(n,k)^3 f(k), with Franel numbers f(k) = sum_j C(k,j)^3.

**Franel recurrence** (classical): (n+2)^2 f(n+2) = (7n^2+21n+16) f(n+1) + 8(n+1)^2 f(n).
Use (n+2-j)C(n+2,j) = (n+2)C(n+1,j) and its analogue one level down to write everything over C(n+2,j)^3.
After multiplication by ((n+1)(n+2))^3, the partial sum over j <= J of the summand equals

    (n+2-J)^3 C(n+2,J)^3 (n+1)^2 v(n,J+1),
    v(n,k) = 4k^3 - 18k^2 n - 30k^2 + 27k n^2 + 93kn + 78k - 14n^3 - 74n^2 - 128n - 72.

This follows by induction on J (a polynomial identity, using (J+1)C(n+2,J+1) = (n+2-J)C(n+2,J)). At J = n+2 it vanishes.

**Recurrence for a.** For n >= 3, P(n)a(n) = A(n)a(n-1) - B(n)a(n-2) + C(n)a(n-3), where

    P(x) = x^4 (21x^2-77x+71)
    A(x) = 3(189x^6-1071x^5+2361x^4-2640x^3+1656x^2-560x+80)
    B(x) = 3(3x-4)(63x^5-399x^4+1039x^3-1380x^2+920x-240)
    C(x) = 729 (x-2)^4 (21x^2-35x+15).

Replace n by n+3 and multiply by ((n+1)(n+2)(n+3))^3. The summand becomes C(n+3,k)^3 T(n,k) f(k) with

    T(n,k) = -P(n+3)((n+3)(n+2)(n+1))^3 + A(n+3)((n+2)(n+1))^3 (n+3-k)^3
             - B(n+3)(n+1)^3 ((n+3-k)(n+2-k))^3 + C(n+3)((n+3-k)(n+2-k)(n+1-k))^3.

By induction on K, using the Franel recurrence,

    sum_{k<=K} C(n+3,k)^3 T(n,k) f(k)
      = (n+3-K)^3 C(n+3,K)^3 (n+1)^3
        [ (K+1)^2 K w(n,K+1) f(K+1) + 8 (n+2-K)^3 w(n,K+2) f(K) ],

    w(n,k) = 567k^4n^2 + 2457k^4n + 2673k^4 - 3024k^3n^3 - 20286k^3n^2 - 45378k^3n - 33858k^3
      + 6111k^2n^4 + 55860k^2n^3 + 190747k^2n^2 + 288560k^2n + 163251k^2
      - 5544kn^5 - 64533kn^4 - 298506kn^3 - 686156kn^2 - 784003kn - 356286k
      + 1911n^6 + 27139n^5 + 159320n^4 + 494895n^3 + 857931n^2 + 786924n + 298296.

Both the base case and the step are polynomial identities. At K = n+3 the right side is 0. (`cert.py` finds v and w; Lean checks the identities.)

## 2. Bounds on the ratio

Put l(x) = 27x^4-54x^3+48x^2-18x and u(x) = l(x)+15.

**Claim.** l(n)/n^4 < a(n)/a(n-1) < u(n)/n^4 for n >= 6.

For n = 6, 7 check directly. Let n >= 8 and suppose the claim holds for n-1 and n-2.

*Upper bound.* Put c = C(n)(n-2)^4 - B(n) l(n-2), which is positive. From l(n-2)a(n-3) < (n-2)^4 a(n-2) and l(n-1)a(n-2) < (n-1)^4 a(n-1) we get

    l(n-1) l(n-2) P(n) a(n) < [A(n) l(n-1) l(n-2) + c (n-1)^4] a(n-1),

and it suffices that n^4 [A(n) l(n-1) l(n-2) + c (n-1)^4] < u(n) P(n) l(n-1) l(n-2).

*Lower bound.* The same argument with u in place of l at n-1 and n-2, with c' = C(n)(n-2)^4 - B(n)u(n-2) > 0, reduces to l(n) P(n) u(n-1) u(n-2) < n^4 [A(n) u(n-1) u(n-2) + c'(n-1)^4].

After the substitution n = y+8, every polynomial that must be positive (P, l(n-2), c, c' and the two differences) has only nonnegative coefficients in y and a positive constant term.

## 3. Consequences for r(n) = a(n+1)/a(n)

- **r is strictly increasing.** For n >= 5, r(n) < u(n+1)/(n+1)^4 < l(n+2)/(n+2)^4 < r(n+1). For n < 5 check directly. This is again positivity of a polynomial with nonnegative coefficients in y, now with n+1 = y+6.
- **r(n) r(n+2) < r(n+1)^2 for all n >= 0.** For n >= 5 it follows from u(x)u(x+2)(x+1)^8 < l(x+1)^2 x^4 (x+2)^4 with x = n+1 = y+6 (same kind of check). For n < 5 check directly.
- **r(n) -> 27.** For x >= 6, 27 - 54/x <= l(x)/x^4 and u(x)/x^4 <= 27.

This proves part 1.

## 4. The root ratios

Let R(n) = log r(n) and L(n) = log a(n) = R(0)+...+R(n-1). Define

    D(n) = n(n+1)(R(n+1) - R(n)) + 2L(n) - 2n R(n).

Then D(0) = 0, because a(0) = 1, and a direct computation gives

    D(n+1) - D(n) = (n+1)(n+2) (R(n+2) - 2R(n+1) + R(n)) < 0

by the second bullet above. Hence D(n) < 0 for all n >= 1. With q(n) = L(n)/n,

    q(n+2) - 2q(n+1) + q(n) = D(n) / (n(n+1)(n+2)) < 0   (n >= 1),

so exp(q(n+1)-q(n)) = a(n+1)^(1/(n+1))/a(n)^(1/n) is strictly decreasing for n >= 1. Since R(n) -> log 27, its Cesaro means q(n) also tend to log 27, so q(n+1)-q(n) -> 0 and the root ratio tends to 1. This proves part 2. QED

The argument of this section applies to any positive sequence with a(0) = 1 whose consecutive ratios are strictly log-concave.

## Formalization

`SunS l m n` is definition (1.5): the sum over `Finset.Nat.antidiagonalTuple l n` of `Nat.multinomial` to the power m. `Statement` is the conjunction of the two monotonicity claims and the two limits for `SunS 3 3`. The second sequence is treated on n >= 1 through `StrictAntiOn ... (Set.Ici 1)`, with real powers for the roots.

## Verification code

- `explore.py`: checks the recurrence and both inequalities numerically, and gives the ratio expansion.
- `cert0.py`, `cert.py`: compute the telescoping certificates.
- `bnd.py`: finds the thresholds for the ratio bounds.
- `gen.py`: writes `solution.lean`, including the expanded polynomials.

## Prior art and limits of the search

The GitHub issue search, the local tracker copies and several web searches found no earlier proof. Zenodo, the Palomar registry, the citation index and OEIS could not be opened, and the GitHub repository-name search was rate-limited, so novelty is not certain. One GitHub issue naming the paper (lefttosolve2/open-math-agents #276138, whose title concerns the OEIS sequence A228289) could not be opened; only its title was seen. The correctness of the proof does not depend on this.

The approach (bounding ratios from a recurrence) is the usual one for Sun's ratio-monotonicity conjectures.

## References

1. Z.-W. Sun, *A new kind of numbers and related congruences*, arXiv:2607.07638v3.
2. OEIS A141057 (cited from search extracts and the brief; not opened).
