# Clique number at most 15 in the difference subgroup graph implies solvability

**Source.** A. Das, A. Mandal, L. Sarkar, *The Difference Subgroup Graph of a Finite Group*, arXiv:2511.04411v1, Section 7, open issue 5: "ω(D(G)) ≤ 15 implies G is solvable."
Definition 1.2 there: the vertices of D(G) are the non-trivial proper subgroups of the finite group G; distinct H, K are adjacent iff ⟨H,K⟩ = G and HK ≠ G. The paper proves the bound with 7 in place of 15 (Remark 6.1).

**Verdict.** The statement is true, and 15 is best possible (ω(D(S5)) = 16, by an exact computer search). The implication is proved below and formalised in Lean 4 (`solution.lean`). The sharpness remark is a computation only and is not part of the Lean file.

The proof uses neither the classification of finite simple groups, nor Burnside's p^a q^b theorem, nor the lists of primitive groups. It uses Sylow's theorems, the Frattini argument, the simplicity of A5 and three finite checks.

## Preliminaries

Call G *small* if ω(D(G)) ≤ 15. If at least two subgroups pairwise generate G and have proper product sets, none of them is 1 or G and they are distinct, so they form a clique.

**(a) Quotients.** If G → H is onto, preimages of a clique of D(H) form a clique of D(G). So quotients of small groups are small.

**(b) Conjugates.** Let M be a maximal, non-normal subgroup. Then N_G(M) = M. If a⁻¹b ∉ M, then M^a, M^b are distinct maximal subgroups, so they generate G; and M^a M^b = G would give 1 = m a⁻¹ b m' with m, m' ∈ M, so a⁻¹b ∈ M. Hence the [G:M] conjugates form a clique and [G:M] ≤ 15.

**(c) Two classes.** Let M, K be maximal and non-normal with different indices and [G:M] + [G:K] > 15. Then G = MK: otherwise no product M^a K^b is G, and the conjugates of M and K together form a clique of size [G:M] + [G:K].

## Minimal counterexample

Let G be small, non-solvable, of least order. By (a) every proper quotient is solvable. Let N be the last term of the derived series. Then N = [N,N] ≠ 1, and N lies in every non-trivial normal subgroup of G. Put A = |N|. N has no normal Sylow p-subgroup for p | A: it would be characteristic in N, hence normal in G, hence contain N, and N would be a p-group.

For a prime p | A let P be a Sylow p-subgroup of N. N_G(P) ≠ G; let M_p be a maximal subgroup containing N_G(P), and n_p = [G:M_p]. By the Frattini argument G = N_G(P)N = M_p N, so M_p does not contain N; its core is therefore trivial and M_p is not normal. Then:

1. 1 < n_p ≤ 15, by (b).
2. n_p = [N : N∩M_p] divides A.
3. n_p ≡ 1 (mod p): P acts on G/M_p. If gM_p is fixed, then P and g⁻¹Pg are both Sylow p-subgroups of N∩M_p, so mg⁻¹ normalises P for some m ∈ N∩M_p; then mg⁻¹ ∈ M_p and g ∈ M_p. So there is exactly one fixed point.
4. G embeds in S_{n_p} (action on G/M_p), and N, being perfect, embeds in the alternating group: 2A | n_p!. In particular every prime divisor of A is ≤ n_p.

## Arithmetic

By 1 and 3: n_3 ∈ {4,7,10,13}, n_5 ∈ {6,11}, n_7 ∈ {8,15}, n_11 = 12, n_13 = 14, n_2 is odd, and no prime ≥ 17 divides A.

* 13 ∤ A. Otherwise n_13 = 14, so 7 | A; n_7 ≥ 13 gives n_7 = 15, so 5 | A; but n_5 ≥ 13 is impossible.
* 11 ∤ A. Otherwise n_11 = 12, so 3 | A; n_3 ≥ 11 gives n_3 = 13, so 13 | A.
* So n_5 = 6 whenever 5 | A.
* If 7 | A: 5 ∤ A since n_5 = 6 < 7, so n_7 = 8 and 56 | A. Now n_2 ≥ 7 is odd with no prime factor 5, 11, 13, so n_2 = 7 or 9; if n_2 = 9 then 3 | A and n_3 = 7. In both cases **G embeds in S7, 56 | A and 5 ∤ A**.
* If 7 ∤ A and 5 | A: n_5 = 6, so 6 | A; n_3 ≥ 5 gives n_3 = 10; n_2 ∈ {5, 9, 15}.
* If A is a {2,3}-number: if 3 | A then n_3 = 4, so 2 | A, and n_2 = 3 (then 2·4 | 2A | 3!, false) or n_2 = 9 (then 2·9 | 2A | 4!, false). If 3 ∤ A then n_2 > 1 is odd and has a prime factor dividing A, false.

## The case 7 ∤ A, 5 | A

G embeds in S6, so |G| divides 720 and A divides 360.

* n_2 = 15. As 15 + 10 > 15, (c) gives G = M_2 M_3, so 15 divides |M_3| = |G|/10 and 150 divides |G|, which divides 720: false.
* n_2 = 9. Q = N∩M_2 has index 9 in N, so |Q| divides 40 and 5 | |Q|. The number of Sylow 5-subgroups of Q divides 8 and is 1 mod 5, so it is 1. That subgroup R is a Sylow 5-subgroup of N and Q normalises it, so the number of Sylow 5-subgroups of N divides 9 and is 1 mod 5, so it is 1: false, since N has no normal Sylow subgroup.
* n_2 = 5. G embeds in S5, N in A5, and 30 | A. A5 is simple, so it has no subgroup of index 2, and N = A5. So G = A5 or S5. Both have a clique of size 16:
  * A5: for each point a four-group fixing it (5), the 10 subgroups S3 = ⟨(abc),(ab)(de)⟩, one group of order 5;
  * S5: for each point a dihedral group of order 8 fixing it (5), the 10 cyclic groups ⟨(abc)(de)⟩ of order 6, one group of order 5.

  In each list the product of any two orders is less than |G|, so HK ≠ G. That any two generate G is checked by explicit words (in the Lean file).

## The case 7 | A

View G ≤ S7, with 56 | A and 5 ∤ A. After conjugation N contains c: x ↦ x+1. Let s = (1 2)(3 6), let s' be the conjugate of s by x ↦ 3x, and L = ⟨c,s⟩, of order 168 (a copy of GL3(2)).

* *Check 1.* For each t ∈ S7 with t(0) = 0 that is not one of the six maps x ↦ kx, some word in c, t has order 5 or equals s or s'. Since |N| ≥ 56 > 7·6, N contains such a t. As 5 ∤ A, s ∈ N or s' ∈ N; conjugating by x ↦ 3x, which normalises ⟨c⟩, we may take c, s ∈ N.
* *Check 2.* For each t ∈ S7 with t(0) = 0, either t ∈ L or some word in c, s, tct⁻¹, tst⁻¹ has order 5. For t ∈ G these four elements are in N, so the second case is impossible. As G = ⟨c⟩·G_0, where G_0 is the stabiliser of 0 in G, we get G = L. (cs has order 3, so 168 divides |G|.)
* D(L) has a clique of size 16: the 8 subgroups of order 7 and 8 of the 14 subgroups isomorphic to A4. Orders multiply to at most 144 < 168, and generation is checked by words.

This contradicts smallness and proves the theorem. ∎

## Verification

* `solution.lean` contains the statement and the whole proof. The finite checks are done by the Lean kernel (`decide +kernel`), with no extra axioms. The words were found by `words.py` and `gendata.py`; Lean does not trust these scripts.
* `clique.py` lists all subgroups of A5, S5 and GL3(2) and finds the exact clique numbers with the CP-SAT solver: ω(D(A5)) = 21, ω(D(S5)) = 16, ω(D(GL3(2))) = 22. As S5 is not solvable, 15 cannot be replaced by 16. This part rests on the program, not on Lean.

## Prior art and remaining uncertainty

Web searches and the project's tracker and GitHub lookup found no later work on this question. Zenodo, Semantic Scholar and the Palomar registry could not be opened from this machine, so an existing solution there cannot be excluded.

## Reference

A. Das, A. Mandal, L. Sarkar, *The Difference Subgroup Graph of a Finite Group*, arXiv:2511.04411.
