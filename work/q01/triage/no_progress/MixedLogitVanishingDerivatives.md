# MixedLogitVanishingDerivatives.unique_vanishing_order — triage notes

## The formal statement
For real x in (0, 1/2) and m, n >= 1: if aeval x (sigmoidDerivPoly m) = 0 and aeval x (sigmoidDerivPoly n) = 0, then m = n.
Here P_0 = X and P_{k+1} = X(1-X)P_k'. The statement looks correctly formalized. The excluded endpoint x = 1/2 is a genuine common root of every P_{2k}, k >= 1. Since P_n(x) = (-1)^{n+1} P_n(1-x), the interval (0,1/2) covers every common root in (0,1) other than 1/2.

## Reformulation (standard)
Put x = sigma(t) and z = -e^t. Then P_n(sigma(t)) = sigma^{(n)}(t) = -A_n(z)/(1-z)^{n+1}, where A_n(z) = sum_{k>=1} k^n z^k (1-z)^{n+1} is an Eulerian polynomial. Under this map x in (0,1/2) corresponds to z in (-1,0). So the conjecture says this: two distinct Eulerian polynomials A_m and A_n share no root other than z = -1.
- The conjecture would follow from the Sharma–Straus irreducibility conjecture for Euler–Frobenius (Eulerian) polynomials (Canad. Math. Bull. 17 (1974) 265–273): A_n, with the factor (1+z) removed for even n, is irreducible over Q. Different degrees then rule out a common root. I could find no proof of that conjecture. I saw only search extracts, not the paper. They indicate that Sharma and Straus proved only special cases (for example index 2p).
- The case |m - n| = 1 is classical: the zeros of consecutive Eulerian polynomials strictly interlace.

## Computation (exact integer arithmetic, python-flint)
For all 1 <= m < n <= 150, gcd_Q(P_m, P_n) divides X(1-X)(1-2X). So no counterexample exists with m, n <= 150.
For every n <= 150, the nonlinear part of P_n factors over Z as a single irreducible polynomial with multiplicity 1. The script is scratch/Paper_MixedLogitVanishingDerivatives/gcd.py. A run to 260 could not get a compute slot.

## Status
There is no proof. The general case looks as hard as the open irreducibility question for Eulerian polynomials.
Sources I could not open: arXiv, the MIT manuscript PDF, and the Sharma–Straus PDF (I saw search extracts only); Zenodo and Palomar are blocked; GitHub search was rate-limited. The formal-conjectures issue #7939 is the formalization request and is closed by PR #7947, which added the statement.
