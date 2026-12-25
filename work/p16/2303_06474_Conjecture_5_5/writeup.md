# Conjecture 5.5 of arXiv:2303.06474 (universally free numerical semigroups): a proof

**Source.** I. García-Marco, P. A. García-Sánchez, I. Ojeda, Ch. Tatakis, *Universally free numerical semigroups*, arXiv:2303.06474 (v2), J. Pure Appl. Algebra 228 (2024) 107551. Conjecture 5.5, Section 5.

**Verdict.** The conjecture is true for every embedding dimension n ≥ 2. The proof is elementary, and it is formalized in Lean 4 with Mathlib. The checker accepted it (`solution.lean`, id `own_arXiv_2303_06474_Conjecture_5_5_5bd7c090`, axioms: propext, Classical.choice, Quot.sound).

## Exact statement

Let A = {a_1,…,a_n} be the minimal generating set of a numerical semigroup S. That is, the a_i are positive integers, gcd(A) = 1, and no a ∈ A lies in ⟨A∖{a}⟩. By (3.5) of the paper, S is *free for the arrangement* (a_1,…,a_n) if lcm(a_i, gcd(a_{i+1},…,a_n)) ∈ ⟨a_{i+1},…,a_n⟩ for every i ≤ n−1. By Definition 3.6, S is *universally free* (UF) if it is free for every arrangement.

**Conjecture 5.5.** S is UF if and only if there is a nontrivial partition A = B ⊔ C such that lcm(gcd B, gcd C) = lcm(A) and both ⟨B⟩ and ⟨C⟩ are UF numerical semigroups.

**Conventions.**
* ⟨B⟩ is read as ⟨B/gcd(B)⟩, as in the decomposition S = d_1S_1 + d_2S_2 of Section 3. A singleton block gives ⟨1⟩ = ℕ, which is UF vacuously. Taken literally, ⟨B⟩ is not a numerical semigroup when gcd(B) > 1, and the right-hand side could never hold.
* We take n ≥ 2. For n = 1 (S = ℕ, A = {1}), S is UF vacuously but no nontrivial partition exists, so the statement only makes sense for n ≥ 2.
* In the Lean statement, "⟨X⟩ is a UF numerical semigroup" means: X is the minimal generating set of a numerical semigroup, and X is free for every arrangement.

## Proof

Write ℓ(x,y) = lcm(x,y) and M = lcm(A).

**Lemma 0 (set form).** A is UF if and only if, for every a ∈ A and every nonempty T ⊆ A∖{a}, lcm(a, gcd T) ∈ ⟨T⟩.

*Proof.* A condition at position i involves a = a_i and the suffix set T = {a_{i+1},…,a_n}. Conversely, given a and T, list A∖({a}∪T) first, then a, then T. □

**Lemma 1 (scaling).** For g > 0:
* lcm(gx, gcd(gT)) = g·lcm(x, gcd T);
* gy ∈ ⟨gT⟩ if and only if y ∈ ⟨T⟩.

Hence the set-form condition holds for gY if and only if it holds for Y. It is also inherited by subsets. If B ⊆ A, then B/gcd(B) is again the minimal generating set of a numerical semigroup: its elements are positive, its gcd is 1, and a relation b/g ∈ ⟨(B∖b)/g⟩ would give b ∈ ⟨A∖b⟩.

**Lemma 2 (distributivity).** If d | lcm(x,u) and d | lcm(x,v), then d | lcm(x, gcd(u,v)).

*Proof.* Compare exponents: max(x_p, min(u_p, v_p)) = min(max(x_p, u_p), max(x_p, v_p)). By induction, if d | lcm(x,c) for all c ∈ C, then d | lcm(x, gcd C). □

**Lemma 3 (ultrametric).** If A is UF and x, y, z ∈ A are distinct, then ℓ(y,z) ≤ max(ℓ(x,y), ℓ(x,z)).

*Proof.* Put d = lcm(x, gcd(y,z)). Since A is UF, d = uy + vz with u, v ∈ ℕ. Also d | ℓ(x,y) and d | ℓ(x,z).
* If v = 0, then y | d | ℓ(x,z), so ℓ(y,z) | ℓ(x,z).
* If v > 0, write ℓ(x,y) = kd with k ≥ 1. Then kvz = ℓ(x,y) − kuy is a positive multiple of both y and z, and it is at most ℓ(x,y). So ℓ(y,z) ≤ kvz ≤ ℓ(x,y). □

**Only if.** Let n ≥ 2 and let A be UF. Choose distinct x_0, y_0 ∈ A with Δ := ℓ(x_0, y_0) maximal among pairs of distinct elements. Define

C = {t ∈ A : t ≠ x_0, ℓ(x_0,t) = Δ},  B = A∖C.

Then x_0 ∈ B and y_0 ∈ C.

*Every cross pair has lcm Δ.* Take b ∈ B and c ∈ C. If b = x_0, then ℓ(b,c) = Δ by the definition of C. Otherwise ℓ(x_0,b) < Δ = ℓ(x_0,c). Lemma 3 applied to the triple (b; x_0, c) gives Δ = ℓ(x_0,c) ≤ ℓ(b,c), and maximality gives ℓ(b,c) ≤ Δ.

*The lcm condition holds.*
* Every a ∈ A divides some cross lcm, which equals Δ. So M | Δ, and Δ = ℓ(x_0,y_0) | M, hence M = Δ.
* lcm(gcd B, gcd C) divides ℓ(x_0,y_0) = Δ.
* Lemma 2, applied twice, gives Δ | lcm(gcd B, gcd C).

So lcm(gcd B, gcd C) = lcm(A). Finally, B/gcd B and C/gcd C are minimal generating sets of UF numerical semigroups by Lemma 1.

**If.** Let A = B ⊔ C with lcm(g_B, g_C) = M, where g_B = gcd B and g_C = gcd C, and with B/g_B and C/g_C UF. By Lemma 1, B and C satisfy the set-form condition. Take a ∈ A and a nonempty T ⊆ A∖{a}. By symmetry we may assume a ∈ B.
1. *T ⊆ B.* This is the condition for B.
2. *T ⊆ C.* Then g_B | a and g_C | gcd T, so M | lcm(a, gcd T). Every t ∈ T divides M, so lcm(a, gcd T) = k·t ∈ ⟨T⟩.
3. *T meets both B and C.* Put X = gcd(T∩B) and Y = gcd(T∩C). As in case 2, lcm(a,Y) is a multiple of M, while lcm(a,X) divides M. Lemma 2 then gives lcm(a, gcd T) = lcm(a, gcd(X,Y)) = lcm(a,X). This lies in ⟨T∩B⟩ ⊆ ⟨T⟩ by the condition for B.

By Lemma 0, A is UF. □

The minimality of A is never used. Both directions hold for every finite set of positive integers with gcd 1 and at least two elements.

## Verification
* `check.py`: a brute-force check on 1987 structured random sets with n = 3, 4, of which 588 are UF. For n ≤ 4 it confirms that the list definition and the set form agree, and that UF holds exactly when the partition exists.
* `solution.lean`: the full formal proof. Statement: `Swarm.Statement`; theorem `Swarm.solution`. The checker printed PASS.

## Prior and concurrent work
* No published resolution was found. I ran prior.py and web searches; Zenodo, Semantic Scholar and Palomar were blocked here.
* GitHub issue the-omega-institute/trureturing#45835 (open, 2026-12-19) "preregisters" a candidate proof. It uses the same idea, a three-element lcm inequality plus a split by lcm level, and says it is still subject to Lean elaboration. I read the issue body through the GitHub search API. The argument above and its formalization were done and checked independently here. That issue should be credited as concurrent and possibly earlier.

## Remaining uncertainty
The only interpretive choices are the two conventions above (normalized blocks, n ≥ 2). Both are forced by the wording of the conjecture.
