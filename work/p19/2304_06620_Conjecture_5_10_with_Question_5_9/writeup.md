# Conjecture 5.10 of arXiv:2304.06620: part (i) proved, part (ii) still open

**Source.** A. Karandikar and A. Dutta, *Improved lower bounds for Queen's Domination via an
exactly-solvable relaxation*, arXiv:2304.06620 (Electron. J. Combin., 2024). Section 5 has
Question 5.9 and Conjecture 5.10.

**Statement (as printed).** Question 5.9: what are the subsets S of {0,1,...,e-1} such that
for all x, y in S, x+y mod e or x-y mod e is in S? Conjecture 5.10: every odd-sized solution S
of Question 5.9 satisfies
(i) 0 ∈ S, and
(ii) S ∪ {e} is symmetric about e/2.

Given (i), (ii) is the same as S = -S in Z/e. The brief stated this correctly. The pairs x, y
may be equal, and both orders count.

**Verdict: partial.**
- Part (i) is proved here, and it holds in every abelian torsion group. The proof is checked
  in Lean (theorem `part_i` in `draft.lean`, in the paper's own formulation with natural
  numbers mod e; it compiles with no sorry).
- Part (ii) is reduced to a statement about the "asymmetric part" A = S \ (-S). That statement
  is checked by computer but not proved.

## Prior art
- `prior.py`: no tracker hit and no repository naming the paper. Several GitHub queries were
  rate-limited. Zenodo, the Palomar registry and Semantic Scholar are blocked here and were
  not searched.
- Web search found nothing that settles the conjecture.
- The closest work is Dubickas–Smyth, arXiv:2602.00631 (I read the text). They classify
  "one-subsets", where exactly one of g+h, g-h lies in S. That is a stricter hypothesis, so it
  does not settle this problem. Their argument for "0 ∉ S implies S = -S" uses the
  exactly-one property (3n ∉ S), so it does not carry over. The argument below is different.

## Computations
- Exhaustive enumeration in Z/e for all e ≤ 26 (`enum.cpp`): every solution with S ≠ -S has
  even size, and every solution without 0 is symmetric. So the conjecture holds for e ≤ 26.
- Non-cyclic abelian groups (`groups.cpp`): the same holds in Z2², Z2xZ4, Z2³, Z3², Z2xZ6,
  Z4², Z2xZ8, Z2²xZ4, Z3xZ6, Z2xZ10, Z2xZ12, Z2²xZ6 and Z5². The cyclic groups Z/12, Z/18, Z/20
  and Z/24 were also run through this program.
- Structure seen in all these data: if A ≠ ∅, then A = a + P, where P = {g : S+g = S} is the
  stabilizer of S. Also, for a, b ∈ A: a-b ∈ S and 2a-b ∈ A (`lem.py`, groups of order ≤ 18).

## Proof of part (i), in any abelian group G in which every element has finite order

Let S be a finite subset of G such that for all x, y ∈ S, x+y ∈ S or x-y ∈ S.

**Lemma 1.** If 0 ∉ S, then -x ∈ S for every x ∈ S.

*Proof.* Let n ≥ 1 with nx = 0. Since nx = 0 ∉ S, there is a least m ≥ 1 with mx ∉ S.
Then jx ∈ S for 1 ≤ j < m, and m ≥ 2 because x ∈ S.
- If m = 2k: take x = y = kx (with k ≥ 1). Then kx+kx = mx ∉ S and kx-kx = 0 ∉ S, which is
  impossible.
- If m = 2k+1 with k ≥ 1: take the pair (kx, (k+1)x). Its sum is mx ∉ S, so its difference
  kx - (k+1)x = -x is in S. ∎

**Lemma 2.** If 0 ∉ S, then no x ∈ S has 2x = 0.

*Proof.* If 2x = 0, then x+x = 0 and x-x = 0, so the pair (x, x) forces 0 ∈ S. ∎

**Theorem (part (i)).** If |S| is odd, then 0 ∈ S.

*Proof.* Suppose 0 ∉ S. By Lemmas 1 and 2, x ↦ -x is an involution of S with no fixed point,
so |S| is even. ∎

For Z/e this is part (i) of Conjecture 5.10. It also shows that any solution without 0 is
symmetric and has even size.

## Reduction of part (ii)

Let 0 ∈ S. Define T = {x ∈ S : 2x = 0} and A = {x ∈ S : -x ∉ S}.

1. T is a subgroup. For x, y ∈ T we have x+y = x-y, so x+y ∈ S, and 2(x+y) = 0. So T is
   closed under addition and contains 0, and is therefore a subgroup of G[2]. Hence |T| = 1 or
   |T| is even.
2. T acts freely on A by translation. Let a ∈ A and t ∈ T. Then a+t = a-t, so a+t ∈ S.
   Suppose -(a+t) ∈ S. Since -(a+t) + t = -a and -(a+t) - t = -a, the pair (-(a+t), t) forces
   -a ∈ S, which is false. So a+t ∈ A.
3. The set S ∩ (-S) \ T splits into pairs {x, -x}. Hence |S| ≡ |T| + |A| (mod 2).
4. If |T| is even, then |A| is a multiple of |T| by step 2, so |S| is even. So an odd-sized S
   has T = {0}, and then |S| ≡ 1 + |A| (mod 2).

**Consequence.** Part (ii) of the conjecture, in any finite abelian group, is equivalent to:

> (★) If 0 ∈ S, S contains no element of order 2, and A ≠ ∅, then |A| is odd.

For Z/e, the hypothesis "no element of order 2" just says that e is odd or e/2 ∉ S.

The data suggest how (★) might be proved:
- Conjecture: A = a + P, where P = Stab(S) has odd order. P has odd order because
  P = 0 + P ⊆ S and T = {0}.
- A weaker sufficient statement: for a fixed a ∈ A and every b ∈ A, both 2a - b ∈ A and
  b - a ∈ S. Then b ↦ 2a - b is an involution of A whose only fixed point is a, since b - a
  would otherwise be an element of order 2 in S. So |A| would be odd.

Both statements hold in all the data above. **Neither is proved.**

I tried to derive them from the local closure rules ("u, v ∈ S and u+v ∉ S imply u-v ∈ S and
v-u ∈ S"). That does not work:
- The rules have infinite models in Z² (found with SAT, `sat2.py`).
- In Z/e the contradictions found by SAT need chains of clauses whose length grows with e
  (`t2.py`).

So a proof of (★) needs a global, wrap-around argument similar to Lemma 1, and I have not found
one.

## Lean
- `draft.lean` contains the faithful `Statement`: e ≥ 1, S ⊆ range e, the condition with
  (x+y) % e and (x+e-y) % e, |S| odd ⇒ 0 ∈ S ∧ ∀ x ∈ insert e S, e - x ∈ insert e S.
- It also contains complete proofs of the following, with no sorry in these theorems:
  - `even_card_of_neg`
  - `neg_mem_of_zero_not_mem` (Lemma 1, for any abelian group)
  - `zero_mem_of_odd` (part (i), for any abelian group of finite exponent)
  - `part_i` (part (i) for the paper's statement)
- `solution` has `sorry` only for part (ii).
- `draft.lean` compiles: the probe exits 0, and the only warning is the `sorry` in `solution`.
  It has not been submitted, since `solution` is not complete.

## Uncertain or remaining
- Part (ii), that is (★), is open. The evidence for it is exhaustive up to e = 26 and in the
  non-cyclic groups listed above.

## Files
`enum.cpp`, `groups.cpp`, `lem.py`, `sat2.py`, `sat3.py`, `sat4.py`, `t1.py`, `t2.py`,
`t3.py`, `draft.lean`.

---

# Second pass (counterexample search first, then a sharper reduction)

**Verdict of this pass: still partial.** I found no counterexample. Part (ii) is now reduced to a
cleaner statement, the Main Lemma below, which I checked by SAT much further than before. The
Main Lemma itself is **not proved**.

## Counterexample search
- `mainlemma.py` uses SAT (CaDiCaL via python-sat). It searches for S with 0 ∈ S, the condition
  of Question 5.9, trivial stabilizer, and |S \ -S| >= 2. It found **no such S** in:
  - Z/n for every 3 <= n <= 64;
  - Z2², Z2xZ4, Z3², Z2xZ6, Z4², Z2xZ8, Z2²xZ4, Z3xZ6, Z2xZ10, Z5², Z2xZ12, Z2²xZ6, Z3xZ9,
    Z4xZ8, Z2²xZ8, Z6², Z2xZ14, Z2xZ16, Z3xZ12, Z2xZ18, Z7², Z2³xZ6, Z4xZ12, Z3xZ15, Z5xZ10,
    Z2xZ20, Z4xZ10, Z2²xZ10, Z3³, Z3²xZ6, Z8², Z4³, Z2xZ4xZ8, Z2xZ32.
- Sanity check of the encoding: if the aperiodicity clauses are dropped, the solver at once
  finds S with |A| >= 2 in Z/9, Z3² and Z/12. Those are periodic examples, such as
  S = {0,2,3,5,6,8} in Z/9.
- By the reduction below, this confirms Conjecture 5.10 for every e <= 64. The earlier pass
  had e <= 26.
- `data.cpp` enumerates exactly, up to multiplication by units, all aperiodic asymmetric
  solutions in Z/e for e <= 30. Every one has |A| = 1, so the Main Lemma cannot be
  strengthened to |A| = 0.

## Reduction of (ii) to the Main Lemma (proved)
Let G be a finite abelian group and S ⊆ G a solution: for all x, y ∈ S, x+y ∈ S or x-y ∈ S.
Let P = {g : S+g = S} be the stabilizer of S, A = S \ (-S), and T = {t ∈ S : 2t = 0}.

**Lemma A.** T ⊆ P.
*Proof.* Let t ∈ T and x ∈ S. Then x-t = x+t, so the pair (x, t) gives x+t ∈ S. Hence
S+t ⊆ S, and S+t = S because S is finite. ∎

**Lemma B.** Let π : G → G/P. Then S̄ = π(S) is a solution in G/P with trivial stabilizer.
Moreover S = π⁻¹(S̄), |S| = |P|·|S̄|, and A = π⁻¹(S̄ \ -S̄).
*Proof.* S is a union of P-cosets, and so is -S, since P = -P. For the solution property, lift
x̄, ȳ to x, y ∈ S and push x+y or x-y forward. If S̄ + ḡ = S̄, then S+g = S, so ḡ = 0. Finally
x ∈ -S iff -x̄ ∈ S̄. ∎

**Lemma C.** If 0 ∈ S and S has trivial stabilizer, then |S| ≡ 1 + |A| (mod 2).
*Proof.* By Lemma A, T = {0}. So x ↦ -x is a fixed-point-free involution of (S ∩ -S) \ {0}. ∎

**Main Lemma (conjectured, not proved).** If 0 ∈ S and S has trivial stabilizer, then
|S \ -S| <= 1.

**Theorem.** The Main Lemma for finite cyclic groups implies Conjecture 5.10 (ii). The Main
Lemma for all finite abelian groups implies the analogue of the conjecture in all of them.
*Proof.* Let |S| be odd. By part (i), proved above, 0 ∈ S. Every quotient of a cyclic group is
cyclic. With Lemma B, |S̄| = |S|/|P| is odd and 0 ∈ S̄. By Lemma C, |Ā| is even. By the Main
Lemma, |Ā| <= 1, so Ā = ∅. By Lemma B, A = ∅, that is S = -S. In Z/e, given 0 ∈ S, this is
the statement that S ∪ {e} is symmetric about e/2. ∎

Equivalently, the Main Lemma says: for every solution with 0 ∈ S, the set A is empty or a single
coset of Stab(S). This fits all the data of the first pass.

## A small wrap-around lemma (proved)
If 0 ∈ S and a ∈ A, let m >= 1 be least with m·a ∉ S. It exists because (ord a - 1)·a = -a ∉ S.
Then m is even, and -2a, -4a, ..., -(m-2)a ∈ S.
*Proof.* For 1 <= i <= m-1, both ia and (m-i)a lie in S, and their sum ma does not. So the
difference (2i-m)a lies in S. If m were odd, then m >= 3, and i = (m-1)/2 would give -a ∈ S. ∎

## Empirical lemma that would be a step (not proved)
For a ∈ A, every bottom s of an a-run (s ∈ S, s-a ∉ S) satisfies -s ∈ S. Equivalently,
a, b ∈ A implies b-a ∈ S. This holds for all solutions in Z/n with n <= 16 (`props.py`). It
fails in Z, for example with S = N, so a proof must use finiteness.

## Sources not opened
- Zenodo, the Palomar registry and Semantic Scholar are blocked here.
- GitHub issue search was rate-limited.
- The authors' script repository (github.com/architkarandikar/queens-domination) was not
  cloned.
