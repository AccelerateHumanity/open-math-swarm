# A counterexample of order 1500 to "character table sum >= character degree sum"

**Source.** A. Ayyer, H. K. Dey, D. Paul, *How large is the character degree sum compared to the
character table sum for a finite group?*, arXiv:2406.06036v1, Conjecture 1.1.

**Statement.** For a finite group G let s(G) be the sum of all entries of the complex character table
(rows: irreducible characters, columns: conjugacy classes) and Gamma_e(G) the sum of the degrees
chi(1). *For all finite groups G, s(G) >= Gamma_e(G). In addition, s(G) = Gamma_e(G) if and only if G
is abelian.* The authors credit the inequality to Fields (1975, Remark 3 after Theorem 2).

**Verdict.** False. For G = 5^{1+2}_+ : Dic3, of order 1500, s(G) = 184 < 192 = Gamma_e(G).
The inequality itself fails, so the conjecture is false whatever the status of the equality clause.
A first counterexample, 5^{1+2}_+ : SL(2,3) of order 3000 with (s, Gamma_e) = (201, 276), was found by
an earlier agent of this project (the "scout"); it is re-proved below. The order-1500 group is new here.

## The groups

Let E = 5^{1+2}_+ be the extraspecial group of order 125 and exponent 5, with centre Z of order 5 and
E/Z = F_5^2 =: V. SL(2,5) acts on E, trivially on Z and naturally on V. Let H be a subgroup of
SL(2,5) of order prime to 5 such that no non-identity element has eigenvalue 1; for
H of order prime to 5 this is automatic, because an element of SL(2,5) with eigenvalue 1 is unipotent.
So H acts freely on V \ {0}, with k = 24/|H| orbits. Put G = E : H.

Explicitly, for H = Dic3 = <a, b> with a = [[0,-1],[1,1]] (order 6) and b = [[0,2],[2,0]] (order 4,
b a b^-1 = a^-1), G is the set of (v, z, h), v in F_5^2, z in F_5, h in H, with product
(v,z,h)(v',z',h') = (v + hv', z + z' + 3 w(v, hv'), hh'), where w((x,y),(X,Y)) = yX - xY.

## Proof

Write S = s(H) and D = Gamma_e(H).

**Irreducible characters of G.**

1. The characters lambda of H, inflated to G.
2. For each of the k orbits O of H on the nontrivial characters of V, the induced character chi_O of
   degree |H|. It is irreducible since stabilisers are trivial, and it vanishes off E.
3. For each of the 4 nontrivial characters c of Z, the E-representation of degree 5 with central
   character c is H-invariant, and extends to a representation W_c of G since gcd(|E|,|H|) = 1. By
   Gallagher's theorem the irreducible characters above c are W_c lambda, lambda in Irr(H).

Hence Gamma_e(G) = D + k|H| + 4*5*D = 21 D + 24.

**The table sum.** For chi in Irr(G) let c(chi) = <chi conj(chi), sum of all irreducible characters>,
the number of constituents of chi conj(chi) with multiplicity. Then s(G) = sum over chi of c(chi):
by column orthogonality, sum_chi chi(g) conj(chi(g)) = |C_G(g)|, so
sum_chi c(chi) = sum_psi |G|^-1 sum_g |C_G(g)| conj(psi(g)) = sum_psi sum_C conj(psi(C)) = s(G).

* *Types 1 and 2 together* contribute s(G/Z), as they are Irr(G/Z), and all constituents involved are
  characters of G/Z. The group G/Z = V : H is a Frobenius group; summing its table by columns gives
  D + k|H| for the identity, D - 1 for each of the k classes in V \ {0}, and the column sums of H
  for the remaining classes (the chi_O vanish there). So s(G/Z) = S + k|H| + k(D - 1) = S + 24 + k(D-1).
* *Type 3.* |W_c|^2 is 25 on Z, 0 on E \ Z, and equals |C_V(h)| = 1 at elements that are conjugate to
  zh with h != 1 in H; so |W_c|^2 = 1 + sum_O chi_O. Since chi_O vanishes off E, lambda conj(lambda)
  chi_O = lambda(1)^2 chi_O. Hence c(W_c lambda) = c(lambda) + k lambda(1)^2, and the sum over
  lambda is S + k|H| = S + 24.

Therefore **s(G) = S + 24 + k(D-1) + 4(S + 24) = 5S + 120 + k(D-1)** and **Gamma_e(G) = 21D + 24**.

| H | order of G | k | S | D | s(G) | Gamma_e(G) |
|---|---|---|---|---|---|---|
| Q8 | 1000 | 3 | 8 | 6 | 175 | 150 |
| Dic3 | 1500 | 2 | 10 | 8 | **184** | **192** |
| SL(2,3) | 3000 | 1 | 14 | 12 | **201** | **276** |

For Dic3: degrees 1,1,1,1,2,2, so D = 8; c(lambda) = 1 for the four linear characters and
c(lambda) = 3 for the two of degree 2 (for each, lambda conj(lambda) = 1 + (sign) + (degree 2)), so S = 10.
For SL(2,3): degrees 1,1,1,2,2,2,3; c = 1,1,1,2,2,2,5; D = 12, S = 14. QED

**Consequence.** Both sums are multiplicative on direct products (Proposition 2.7 of the paper), so
s(G^n)/Gamma_e(G^n) = (23/24)^n for the order-1500 group and (201/276)^n for the order-3000 group:
the ratio s/Gamma_e has infimum 0 over finite groups, and no bound s >= c Gamma_e with c > 0 holds.

## Verification

* **Lean 4.** `solution.lean` (accepted by the project checker, id `own_arXiv_2406_06036_Conjecture_1_1_751820f6`, standard axioms only) proves `theorem solution : ¬ Statement`, together with
  `degreeSum_G : degreeSum G = 192` and `tableSum_G : tableSum G = 184`, for the order-1500 group.
  The proof does not use the derivation above. It writes the 32 representations as explicit matrices
  over Z[zeta_5, i] (with 1/5), checks that each character has norm 1, and gets completeness from
  sum chi_i(1) chi_i = |G| delta_1 and the orthogonality relations in Mathlib.
* **Exact computation.** `verify.py` (Python, integer arithmetic in Z[zeta_5, i]) builds the 32 x 32 table,
  checks orthogonality exactly, and prints s = 184, Gamma_e = 192.
* **GAP.** `check.g` builds E : H for all H in Aut(E) centralising Z(E) with |H| prime to 5, up to
  conjugacy, and computes the tables with GAP's own algorithm. Output (s, Gamma_e): C2 (142,66), C3 (151,87),
  C4 (158,108), C6 (170,150), Q8 (175,150), Dic3 (184,192), SL(2,3) (201,276).

## What is not settled

* Whether 1500 is the least order of a counterexample. The authors checked all orders up to 200. `search.g`
  (GAP small groups library) found none among the non-nilpotent groups of order 200 to 420, except that
  orders 320 and 384 were skipped, and that nilpotent groups (so all groups of prime-power order) were not
  tested. Nothing between 421 and 1499 was searched systematically.
* Whether s(G) = Gamma_e(G) can happen for a nonabelian G. The Lean proof refutes the conjecture through the
  inequality only.

## Prior art and access

Web searches (content, title, authors, counterexample phrasings) and the project's lookup on GitHub and
public trackers found no earlier proof or counterexample. Zenodo, the Palomar registry and Semantic Scholar
(citing papers) could not be opened from this machine. Fields' 1975 paper was not opened; its remark is cited
through arXiv:2406.06036.

## References

* A. Ayyer, H. K. Dey, D. Paul, arXiv:2406.06036.
* K. L. Fields (1975), as cited in arXiv:2406.06036 [Fie75] (not opened).
* I. M. Isaacs, *Character Theory of Finite Groups*, Cor. 6.17 (Gallagher), Cor. 8.16 (coprime extension);
  standard results quoted from memory.
* L. Solomon (1961), as cited in arXiv:2406.06036 [Sol61] (not opened).
