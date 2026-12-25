# Conjecture 4.1 of Chapelier-Laget and Fromentin is false

**Source.** N. Chapelier-Laget, J. Fromentin, *A counterexample to a Brenti-Carnevale conjecture*,
arXiv:2412.19593v1, Conjecture 4.1 (p. 8).

**Statement (quoted).** "For any W ≠ W(F_4), for any k ≥ 3, for any h ≥ 1, the polynomial B_{k,h}(q)
is unimodal. For W = W(F_4), the polynomial B_{k,h}(q) is unimodal when k ≥ 4 and for any h ≥ 1."

**Definitions (Section 4 of the paper).** W is a finite Weyl group with root system Φ, positive roots
Φ⁺ and simple roots α_i; ht(Σ a_i α_i) = Σ a_i; Φ(w) = {α ∈ Φ⁺ : w⁻¹(α) ∈ Φ⁻};
L_{k,h}(w) = #{α ∈ Φ(w) : ht(α) ≡ h mod k}; B_{k,h}(q) = Σ_{w∈W} q^{L_{k,h}(w)}. A polynomial is
unimodal if its coefficients weakly increase up to some index and weakly decrease from there on.

**Verdict.** False. The smallest irreducible counterexample is W = W(G_2), k = 3, h = 2:

  B_{3,2}(q) = 5 + 2q + 5q².

The disproof is checked in Lean (`solution.lean`). The F_4 half also fails, by computation (below).

## Proof by hand

Let α be the short and β the long simple root of G_2. The positive roots in angular order are

  α, 3α+β, 2α+β, 3α+2β, α+β, β   with heights 1, 4, 3, 5, 2, 1.

W has 12 elements, and the sets Φ(w) are exactly the initial and the final segments of this list
(two reduced words of the longest element, read from either end; the empty and the full segment occur
in both families and are counted once: 7 + 5 = 12). For k = 3, h = 2 only 3α+2β (height 5) and α+β
(height 2) count; they are the 4th and the 5th root.

- Initial segments of length 0,...,6 contain 0,0,0,0,1,2,2 of them.
- Final segments of length 1,...,5 contain 0,1,2,2,2 of them.

So the value 0 occurs 4+1 = 5 times, the value 1 occurs 1+1 = 2 times, and the value 2 occurs
2+3 = 5 times. The coefficients 5, 2, 5 are not unimodal. ∎

W(G_2) is an irreducible finite Weyl group and is not W(F_4), k = 3 ≥ 3 and h = 2 ≥ 1, so all the
hypotheses hold.

## Lean

`solution.lean` (Lean 4.36 with Mathlib) states the conjecture for every finite reduced
crystallographic root system over ℝ with a base, using Mathlib's `RootPairing`, `Base.height` and
`weylGroup`, and proves `¬ Statement`. It constructs G_2, proves that it is a reduced, crystallographic
and irreducible root system with base {α, β}, determines its Weyl group, and proves
`modLengthPoly G2base 3 2 = 5 + 2 * X + 5 * X ^ 2`. Checker: PASS, id
`own_arXiv_2412_19593_Conjecture_4_1_9cc976bb`; axioms propext, Classical.choice, Quot.sound only.

Reading choices: the paper does not say "irreducible", so `Statement` does not either; the
counterexample is irreducible, so nothing depends on this. "W = W(F_4)" is expressed as: the Cartan
matrix is that of F_4 after numbering the simple roots.

## All exceptions in small rank (computation, not a Lean proof)

`scan.cpp` runs through every element of W and, with H the largest height, every k from 3 to H+1 and
every h from 1 to k. This covers all k ≥ 3 and h ≥ 1: only h mod k matters, and for k ≥ H+1 a class
consists of the roots of one single height, as for k = H+1. The program also asserts that every
coefficient list is palindromic, which Proposition 4.1(3) of the paper requires. In type C_n the long
simple root is last, in type B_n the short one.

| W | (k,h) | coefficients |
|---|---|---|
| G_2 | (3,2) | 5 2 5 |
| B_3 | (3,1) | 1 16 14 16 1 |
| C_3 | (4,1) | 1 16 14 16 1 |
| B_4 | (4,3) | 31 116 90 116 31 |
| B_4 | (5,2) | 23 116 106 116 23 |
| C_4 | (4,2) | 16 128 96 128 16 |
| D_4 | (3,2) | 23 52 42 52 23 |
| B_5 | (5,4) | 310 1160 900 1160 310 |
| D_6 | (5,3) | 239 2830 5729 5444 5729 2830 239 |
| D_7 | (6,4) | 6440 40320 76440 76160 76440 40320 6440 |
| F_4 | (4,1) | 1 31 132 281 262 281 132 31 1 |
| F_4 | (4,3) | 70 140 250 232 250 140 70 |
| F_4 | (5,4), (7,3), (7,4) | 95 340 282 340 95 |
| F_4 | (6,5) | 93 348 270 348 93 |
| F_4 | (8,2) | 24 384 336 384 24 |
| E_6 | (5,4), (7,3), (7,4) | 719 5928 13017 12512 13017 5928 719 |
| E_7 | (6,5) | 9332 90541 191544 339204 559572 522654 559572 339204 191544 90541 9332 |
| E_7 | (11,6) | 40264 331968 728952 700672 728952 331968 40264 |
| E_8 | (10,9) | 2239680 21729840 45970560 81408960 134297280 125436960 134297280 81408960 45970560 21729840 2239680 |

No exception was found in A_2,...,A_10, B_2, B_6,...,B_9, C_5,...,C_9, D_5, D_8, D_9.
So the table is complete for irreducible W of rank at most 9, as far as `scan.cpp` is correct
(for A_1 there is nothing to check). The E_8 run visited all 696729600 elements.

- `check_small.py` recomputes the lists for G_2, B_3, C_3, D_4, B_4, C_4 and B_5 from explicit
  coordinates (signed permutations; the dihedral action for G_2), without using `scan.cpp`. They agree.
- For F_4 and k = 3 all three polynomials are unimodal in this computation, so the exclusion of
  k = 3 for F_4 in the conjecture is not explained by it.
- In type A nothing fails, so Conjecture 1.2 of the paper (Brenti-Carnevale, Conjecture 6.3) is not
  touched.
- Whether there are finitely many exceptions among irreducible W is open; no corrected conjecture is
  claimed here.

## Why the authors' checks did not show this

The paper reports checks for B_n and D_n with n ≤ 10 "for all adequate choices of k, h". Its public
repository (github.com/jfromentin/coxmodlen, commit 7bd8f71) contains data for k = 2 and k = 3 only,
and none for G_2 or the other exceptional types.

1. The file `results/typeB/mod3/res_B3_for_3_1.txt` already lists 1, 16, 14, 16, 1, which is not
   unimodal. The authors' own data therefore contradict the conjecture.
2. The formula for type B in `src/element.hpp` counts the pairs (-i,i) of the signed permutation in
   window positions. They correspond to no further root; they affect the result when some 2i ≡ h mod k,
   and the final division by 2 does not remove them in general. For k = 2, h = 1 they do not occur, so
   the k = 2 tables are right. For B_4, k = 3, h = 2 the file has 16, 48, 92, 134, 54, 34, 6, which is
   not palindromic and so contradicts Proposition 4.1(3); the definition gives 16, 48, 128, 128, 48, 16.
3. The formula for type D uses 2n-i-j as the height of e_i+e_j, while its inversion test belongs to the
   positive system in which that height is i+j-2. The two agree mod 2 but not mod 3. For D_4, k = 3,
   h = 2 the file has 7, 52, 74, 52, 7; the definition gives 23, 52, 42, 52, 23.

`check_small.py` evaluates the authors' two formulas and reproduces the lists quoted in 1-3.

## Prior work

- Issue 29508 in github.com/the-omega-institute/trureturing (opened 2026-11-12, still open when read)
  preregisters exactly this conjecture and names the witness G_2, k = 3, h = 2, 5+2q+5q² as
  "unverified ... only a lead". The witness was thus public before this work. Its two comments could
  not be read, and no resolution was found in a clone of that repository of 2026-12-25.
- github.com/Okidoki9903/unsolved-science, pull request 2108, treats other parts of the same paper
  (Remark 2.1, a family of Conjecture 1.2, Question 4.1), not Conjecture 4.1.
- Web searches found only the paper itself, in version 1.
- Not reachable, hence not searched: Zenodo, Semantic Scholar, the Palomar registry. The GitHub search
  was cut short by rate limits.

## Reproduce

    g++ -O3 -march=native -o scan scan.cpp && ./scan G 2 && ./scan B 3 && ./scan F 4
    python3 check_small.py
