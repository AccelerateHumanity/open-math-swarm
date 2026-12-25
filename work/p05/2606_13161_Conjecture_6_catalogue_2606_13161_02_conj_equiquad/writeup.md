# Equi-quadrilateral torus maps have at least two straight-ahead components

**Source.** A. Omelchenko, *Exhaustive Generation of Genus-One Knot and Link Diagrams via Maps on the
Torus*, arXiv:2606.13161 (EPTCS 445, 2026), Conjecture 6. The definition of "prime" is made explicit in
the author's arXiv:2601.15512, Definitions 2.8, 2.10, 2.11.

**Verdict.** True. Proved below and in Lean (`solution.lean`, checker id
`own_arXiv_2606_13161_Conjecture_6_conj_equ_bcc5221d`). Primeness is not needed.

## Statement

A 4-regular map with N >= 1 vertices is a pair (alpha, sigma) of permutations of 4N darts: alpha a
fixed-point-free involution, sigma of cycle type (4^N), <sigma, alpha> transitive. Faces are the cycles of
phi = sigma alpha, straight-ahead components are counted by c = #cyc(rho)/2 with rho = sigma^2 alpha
(the paper multiplies from left to right), and the genus is 1 by Euler's formula.

*Conjecture 6.* Every prime equi-quadrilateral (all faces of degree 4) 4-regular map on the torus has c >= 2.
*Permutation form in the paper.* If sigma and phi have cycle type (4^N) and <sigma, alpha> is transitive,
must rho have at least four cycles?

**Theorem.** Let alpha be a fixed-point-free involution and let all cycles of sigma and of phi have
length 4. Then the four darts at any vertex lie in four different cycles of rho. In particular, if there is
a dart, then #cyc(rho) >= 4 and c >= 2.

Transitivity, the genus condition and primeness are not used.

## Geometric reason

The universal cover is the square grid and the map is Z^2/L for a lattice L of translations (the known
classification of 4-regular quadrangulations of the torus, Altshuler, Thomassen). Straight-ahead curves are
images of horizontal and vertical lines, and a translation preserves each of the four directions. The proof
below replaces covering theory by a computation in the rotation group of the grid.

## Proof

Products are now composed from right to left. Write s = sigma, a = alpha. Then s^4 = 1, a^2 = 1,
(as)^4 = 1, and none of s, s^2, a, as has a fixed point. Neither has any conjugate of these.
Put x = s^2 a. In this notation rho = a s^2 = x^{-1}, so rho and x have the same cycles.

1. *Commutation.* Let y = s x s^{-1} = s^{-1} a s^{-1}. From (as)^4 = 1 we get
   asa = s^{-1} a s^{-1} a s^{-1}. Hence xy = s^2 a s^{-1} a s^{-1} = s^3 (asa) = s^{-1} (asa) = yx.
   Also s y s^{-1} = s^4 a s^{-2} = a s^2 = x^{-1}.
2. *Quarter-turns.* Let z = xy, which commutes with x. By step 1, s z s^{-1} = y x^{-1}, so
   z s z^{-1} = z (s z^{-1} s^{-1}) s = xy x y^{-1} s = x^2 s. By induction z^m s z^{-m} = x^{2m} s, and so
   z^m (xs) z^{-m} = x^{2m+1} s, for m >= 0.
   Thus x^n s is conjugate to s (n even) or to xs = s^2 a s = s^2 (a s^{-1}) s^{-2} (n odd).
   If a s^{-1} q = q, then s^{-1} q = aq, so (as)(aq) = a s s^{-1} q = aq, and as has a fixed point,
   which is false. So x^n s has no fixed point for n >= 0.
3. *Half-turns.* s^2 x^{-1} s^{-2} = s^2 a = x, hence x^m s^2 x^{-m} = x^{2m} s^2, and
   x^{2m+1} s^2 = x^m (x s^2) x^{-m} with x s^2 = s^2 a s^2 = s^2 a s^{-2}. So x^n s^2 is conjugate to s^2 or
   to a, and has no fixed point for n >= 0.
4. *Conclusion.* The dart set is finite, so two darts u, v in one cycle of rho satisfy v = x^n u with some
   n >= 0. By steps 2 and 3, for every dart u the darts su and u are in different cycles of rho, and so are
   s^2 u and u. Apply this to the darts d, sd, s^2 d, s^3 d of a vertex: two of them differ by s, by s^2, or are
   s^3 d and d = s(s^3 d). So they lie in four different cycles. QED

## Checks

`check.py` (written independently of the Lean file) uses the paper's convention.

- All labelled maps with N = 1, 2, 3: 1, 12 and 128 maps, minimum of #cyc(rho) equal to 4.
- All 762 lattice quotients with N <= 30: the four darts of each vertex are always in four cycles of rho.
- The hypotheses are not vacuous: prime equi-quadrilateral lattice quotients exist for each N from 2 to 8
  (1, 2, 5, 4, 10, 6, 13 lattices, not reduced up to isomorphism).

The Lean statement contains both forms of the conjecture, with primeness written out from arXiv:2601.15512.
It uses only the axioms propext, Classical.choice and Quot.sound.

## What remains uncertain

The mathematics is formally checked. Novelty is less certain: the result is a short consequence of the
classical description of these maps. We found no source that states it for this conjecture, but GitHub issue
search was rate-limited, and Zenodo, Palomar and Semantic Scholar could not be searched from this machine.
The classification papers are cited from search extracts and were not read; the proof does not use them.

## References

- A. Omelchenko, arXiv:2606.13161; arXiv:2601.15512.
- A. Altshuler, Construction and enumeration of regular maps on the torus, Discrete Math. 4 (1973) (not read).
- C. Thomassen, Tilings of the torus and the Klein bottle and vertex-transitive graphs on a fixed surface,
  Trans. Amer. Math. Soc. 323 (1991) (not read).
