# arXiv:2308.12406 (K. O'Bryant, "Constructing Thick B_h-sets"), Open Question 4, first part

> **Status (added after review):** the answer (yes) already follows from published lemmas: arXiv:1309.6350, Lemma 2.2, and arXiv:1403.4489, Lemma 2.1. This is a Lean-checked proof of a known fact, not a new result. The rest of Open Question 4 is untouched.

## Statement
Let q be a prime power, K = F_{q^2}, theta a generator of K^*, M = q^2 - 1, and
BoseCh_2(q,1) = { a in Z/MZ : theta^a - theta in F_q }  (Definition 1, h = 2, b = 1; q elements).
Question (paper, Section 7, item 4): does BoseCh_2(q,1) always contain two elements whose difference is
relatively prime to q^2 - 1? (Equivalently: does some affine image contain {1,2}?)

## Verdict: yes (claimed_proof, checked in Lean)
In fact BoseCh_2(q,1) always contains two *consecutive* residues a, a+1, so the difference 1 occurs.

### Proof
Let t = theta + theta^q and n = theta^{q+1}. Both lie in F_q, because x -> x^q is a field
automorphism of K of order 2 (Frobenius power; theta^{q^2} = theta), so it swaps theta and theta^q.
x = 1 - theta^q is nonzero (theta^q = 1 would force q^2 - 1 | q, impossible for q >= 2), so x = theta^a
for some a, as theta generates K^*.
* a in B: theta^a - theta = 1 - t, which is in F_q.
* a+1 in B: theta^{a+1} - theta = theta(1 - theta^q) - theta = -theta^{q+1} = -n, which is in F_q.
Hence a, a+1 are in B, with difference 1, which is coprime to q^2-1 (and nonzero since q^2 - 1 >= 3).
Translating by 1 - a gives an affine image containing {1, 2}. QED

More generally (classical: B is a (q+1, q-1, q, 1) relative difference set, Bose 1942), every d with
(q+1) not dividing d occurs exactly once as a difference of B; the argument above is the case d = 1, made explicit.

## Lean
`solution.lean`, accepted by the checker: PASS id=own_arXiv_2308_12406_Open_Question_4_first_8b88afe3
(axioms: propext, Classical.choice, Quot.sound). Formalization: any finite field K with card K = q^2,
q a prime power (IsPrimePow), theta : K with orderOf theta = q^2 - 1; F_q is encoded as {x : x^q = x}
(the roots of X^q - X, which is exactly the subfield of order q); the exponent a in ZMod (q^2-1) is used via a.val.
Conclusion: exists a, b in the set with Nat.Coprime (a - b).val (q^2 - 1).

## Second part (not settled; computational remark only)
Is {0,1,4,10,18,23,25} contained in m*BoseCh_2(q,1)+s mod q^2-1 for some q,m,s?
Since 0,1 are in the image, gcd(m, M) = 1 is forced; then with t = m^{-1} the relative-difference-set
property fixes the translate uniquely, so each q needs only phi(M) checks. `search.cpp` checked all odd
primes 7 <= q <= 1500 (generator theta = c + x in F_q[x]/(x^2 - nonresidue); the choice of generator
only changes the set by a dilation and a translation): no example found. Prime powers that are not primes were not searched.
The same run also confirmed numerically that every odd prime q <= 1500 has a consecutive pair in B
and that B is a relative difference set. The heuristic count of hits is about q^{-3} per q, so an example,
if any, would be at small q.

## Prior art
prior.py (GitHub search partly rate-limited; Zenodo, Palomar, Semantic Scholar blocked) and web searches
found no resolution. The underlying fact is classical (Bose 1942; Halberstam-Laxton 1963), so the
first part is answered by known theory; it is not new: it follows at once from the known description of the difference set, A - A = Z_{q^2-1} minus the nonzero multiples of q+1 (arXiv:1309.6350, Lemma 2.2; arXiv:1403.4489, Lemma 2.1, which calls the lemma known; both predate arXiv:2308.12406). Our contribution is only a short explicit proof checked in Lean.
