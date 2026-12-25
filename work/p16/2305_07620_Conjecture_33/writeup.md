# arXiv:2305.07620 (Billey–Swanson, *Cyclotomic generating functions*), Conjecture 33: counterexample

## Statement (as printed)
Let f(q) = prod_{k=1}^m [a_k]_q/[b_k]_q be in Phi^+ (a polynomial with nonnegative integer coefficients), where
a_1 <= ... <= a_m and b_1 <= ... <= b_m are positive integers and [n]_q = 1+q+...+q^(n-1). Then for every l,
sum_{k<=l} a_k >= sum_{k<=l} b_k and sum_{k>=l} a_k >= sum_{k>=l} b_k.
The paper reports checks for m=7 with entries <= 15 and for all f of degree <= 42.

## Verdict: false (the first family of inequalities fails)

Take m = 42 and
- A = {2^3, 3^7, 8^12, 12^14, 14^5, 18^1} (numerator, exponents are multiplicities),
- B = {1^4, 4^21, 6^14, 7^3} (denominator).

Then f = prod [a]_q / prod [b]_q = Phi_3^8 Phi_4^5 Phi_6 Phi_7^2 Phi_8^12 Phi_9 Phi_12^14 Phi_14^5 Phi_18,
a polynomial of degree 186 whose coefficients are all >= 1 (exact integer computation). At l = 10:
sum_{k<=10} a_k = 3*2 + 7*3 = 27 < 28 = 4*1 + 6*4 = sum_{k<=10} b_k.
(The top-sum inequalities do hold for this example; minimum slack 11.)

The scout's earlier example (degree 644, multisets of size 167, failure by 11 at l=46) is also verified exactly by `verify.py`.

## Verification
- `verify.py` (exact integer arithmetic): builds f as a product of cyclotomic polynomials, derives A and B
  via Moebius inversion, independently checks f * prod(1-q^b) = prod(1-q^a), checks min coefficient, and
  the partial sums. Run: `python3 verify.py 3:8 4:5 6:1 7:2 8:12 9:1 12:14 14:5 18:1`.
- `solution.lean`: Lean 4 / Mathlib formal disproof, accepted by the checker (id
  own_arXiv_2305_07620_Conjecture_33_00e0e290; axioms propext, Classical.choice, Quot.sound only).
  The Statement quantifies over all m, sorted positive a, b : Fin m -> N, and f in Z[X] with nonnegative
  coefficients and f * prod [b_k]_q = prod [a_k]_q (in the domain Z[X] this says f is the quotient), and
  concludes both families of inequalities for all l : Fin m. The proof gives f's coefficient list explicitly
  and checks the polynomial identity by kernel computation on coefficient lists.

## How it was found
Simulated annealing over exponent vectors e_n of prod Phi_n^{e_n} (`sa.cpp`), penalizing negative
coefficients and rewarding negativity of W_t(e) = sum_k min(a_k,t) - min(b_k,t) (the lower partial sum at the
index where the a's pass t is governed by such functionals). Found with t=4. Not claimed minimal.

## Remaining
The second family (sums from the top) was not violated in any example found; its status is open.
Sources not searchable from this machine: Zenodo, Semantic Scholar citations, Palomar registry. Web search
found no prior counterexample; arXiv:2603.22226 (seen in extracts / scout) does not address it.
