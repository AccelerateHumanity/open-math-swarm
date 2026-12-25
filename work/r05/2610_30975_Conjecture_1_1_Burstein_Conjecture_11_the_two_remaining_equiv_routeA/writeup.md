# Descent tops: 2314 ~ 3124 and 2431 ~ 3241 (the last two cases of Burstein's Conjecture 11)

**Source.** A. Burstein, *Distribution of sets of descent tops and descent bottoms on restricted permutations*, DMTCS 26:1 (2025) #8, arXiv:2306.08065, Conjecture 11; restated as Conjecture 1.1 in Z.-R. Zhang, H. Zhao, arXiv:2610.30975.

**Statement.** Destop(π) = {π_i : 1 ≤ i < n, π_i > π_{i+1}}. For all n and all sets S:

- (A) as many 2314-avoiding as 3124-avoiding π in S_n have Destop(π) = S;
- (B) the same for 2431 and 3241.

**Verdict.** Both are true. The proof below is formalized: `solution.lean`, accepted by the checker as `own_arXiv_2610_30975_Conjecture_1_1_Burste_868a1e4a` (axioms propext, Classical.choice, Quot.sound only). The Lean statement is exactly (A) and (B).

**What this gives for Conjecture 1.1.** The other equivalences are published: 1423 ~ 2413 and 3142 ~ 3241 ~ 4132 (Zhou–Zang–Yan, JCTA 204, 2024), 2143 ~ 3421 (Dong–Liu–Zhao, arXiv:2610.01077; Zhang–Zhao), 1243 ~ 3412 (Zhang–Zhao). They are cited, not re-proved or formalized here. That no further pairs are equivalent is a finite computation; the sizes n ≤ 7 do not suffice (4123 and 1432 ~ 4312 still collide, see `extra.py`), and the route C run of this project reports separation at n = 8.

## 1. Types, and one statement for both cases

Give each value x of π a type:

- **M** if x is a right-to-left maximum (everything to its right is smaller);
- **U** if the next letter is larger;
- **D** otherwise (so the next letter is smaller, and x is not a right-to-left maximum).

The type word of π is w = w_1…w_n, where w_x is the type of the value x.

**Theorem.** For every w in {M,D,U}^n, the number of 2314-avoiders with type word w equals the number of 3124-avoiders with type word w.

*Theorem ⇒ (A).* The last letter is the smallest right-to-left maximum, and all other right-to-left maxima are descent tops. So Destop(π) = {D-values} ∪ {M-values except the smallest}, a function of w.

*Theorem ⇒ (B).* Complementation x → n+1−x sends 3124 to 2431 and 2314 to 3241. The value n+1−x is a descent top of the complement iff x is followed by a larger letter in π, i.e. iff x has type U. So Destop of the complement is a function of w. ∎

The theorem also gives the joint equidistribution of Destop with the set of right-to-left maxima in (A), and with right-to-left minima in (B).

## 2. Slots

Read words from right to left: ρ = reverse of π. Then 2314 becomes 4132 (d a c b with a<b<c<d) and 3124 becomes 4213 (d b a c). Remove the values 1, 2, … in turn. After removing the values < v, ρ falls into a list T = (L_0, …, L_{k−1}) of nonempty words (*slots*), separated by the removed letters; at the start T = (ρ). If v = min T lies in L_i = X v Y, removing it replaces L_i by X, Y, leaving out empty words. Let kx, ky ∈ {0,1} say whether X, Y are nonempty. Then

    v has type U iff kx = 1;   type M iff i = 0 and kx = 0;   type D iff i ≥ 1 and kx = 0.

The avoidance condition is remembered by a list s of k natural numbers, the *state*, as follows (q(x) is the slot of x; "x before y" refers to ρ).

**System A (4132).** T fits s if for letters of T
1. there is no d a c b in this order with a<b<c<d;
2. there is no d, c, b with q(d)<q(c), c before b, b<c<d;
3. if q(d)<q(c) and c<d then s[q(c)−1] ≠ 0.

**System B (4213).** T fits s if
1. there is no d b a c in this order with a<b<c<d;
2. there is no d, b, c with d before b, q(b)<q(c), b<c<d;
3. if q(d)<q(c) and c<d then q(c) − q(d) ≤ s[q(d)].

At the start s = [0], and T = (ρ) fits [0] iff ρ avoids the pattern (2 and 3 are empty with one slot).

**Step lemma.** Let v = min T be in slot i. Then T fits s iff slot i is *allowed* and the new list T' fits the new state s', where

- A: allowed iff i = 0 or s[i−1] ≠ 0. Full states: 0^i 1 s[i..] if ky = 1, and 0^i s[i..] if ky = 0.
- B: allowed iff i ≤ s[m]+m for all m<i. Full states: (i+1, i, …, 1) s[i..] if ky = 1, and (i, …, 1, 0) s[i+1..] if ky = 0.

In both cases s' is the full state if kx = 1, and the full state without its first entry if kx = 0.

*Proof.* For letters x, y ≠ v we have q'(x) < q'(y) iff q(x) < q(y), or q(x) = q(y) = i and x is before v and v is before y. The least letter v can only play the least letter of a forbidden configuration.

System A.
- v as a in (1): d before v before c before b. This says q'(d) < q'(c), so it is part of (2) for T'. Conversely every new instance of (2) (d in X, c in Y) arises this way.
- v as b in (2): q(d)<q(c), c before v, c<d is forbidden. This is (3) for T' with entry 0 for the slots 1, … of T' made of letters before v, which is the block of zeros.
- v as c in (3): q(d)<i for some letter d exists iff i ≥ 1, so the condition is s[i−1] ≠ 0, i.e. allowed.
- Letters in Y: their old entry s[i−1] is nonzero by allowedness (if i ≥ 1), and the new entry is 1. Letters in later slots keep their entry.

System B.
- v as a in (1): d, b before v before c; this is part of (2) for T', as before.
- v as b in (2): d before v, q(c)>i, c<d is forbidden. For d in slot m of T' (d before v) the new entry is i−1−m+kx+ky, and q'(c)−m exceeds it exactly when c lies in a slot after Y.
- v as c in (3): for every m<i there is a letter d in slot m, so the condition is i−m ≤ s[m] for all m<i, i.e. allowed.
- For d after v the entries and the differences of slot numbers are unchanged. ∎

Removing v is reversible given (i, kx, ky), and types of the other letters do not change (adjacent letters inside a slot stay adjacent, and none become adjacent). Hence the number of avoiders with type word w is the number of paths [0] → … → [ ] whose steps have types w_1, …, w_n. In system B all states reached satisfy s[m] ≤ s[m+1]+1, and for these "allowed" means i ≤ s[0].

## 3. Operators

For a function φ on states let (Mφ)(s), (Dφ)(s), (Uφ)(s) be the sum of φ over the results of all steps of that type from s; all are 0 at s = [ ]. For a word w = w_1…w_n apply the operators as w_1(w_2(…(w_n φ_0)…)) with φ_0 = 1 at [ ] and 0 elsewhere. The value at [0] is the number of paths. We write words for the composed operators.

Write δ for dropping the first entry, and define formal sums of states. In both systems M(s) = s + δs for s ≠ [ ].

- A: D(b::t) = [b≠0 and t≠[ ]] (1::t + t) + 0::D(t), and U(s) = 1::s + s + 0::D(s).
- B: with inc(x) = (x[0]+1)::x, D(0::t) = 0, D((d+1)::t) = 1::t + 0::δt + inc D(d::δt) for t ≠ [ ], and U(s) = 1::s + 0::δs + inc D(s).

(Take the terms i = 1 or i = 0 of the step lemma first; the other terms are the same sums for the shorter list with 0 or first entry + 1 prepended.) Consequences, for s ≠ [ ]:

- A: D(1::s) = U(s), D(0::s) = 0::D(s).
- B: D(1::s) = 1::s + 0::δs, D(0::s) = 0, D(inc s) = U(s).

**Lemma (relations).** In both systems

    R1:  UM  = U + D + M
    R2:  UDM = UD + DD + DM + M
    R3:  UDD = DUD + UD − DU

*Proof.* R1: UM = U + δU. In both systems δ applied to U(s) gives s + δs + D(s) = M(s) + D(s).

System A. UD(s) = D(1::s) + D(s) + 0::DD(s), so UD = U + D + 0::DD.
- R3: UDD = UD + DD + 0::DDD, and DUD = DU + DD + 0::DDD. Subtract.
- R2: UDM = UM + DM + (0::DD followed by M), and M(0::x) = 0::x + x. So UDM = (U+D+M) + DM + 0::DD + DD = UD + DD + DM + M.

System B. UD(s) = (1::s + 0::δs) + DU(s).
- R3: UDD(s) = D(1::s) + D(0::δs) + DUD(s) = (1::s + 0::δs) + DUD(s) = UD(s) − DU(s) + DUD(s).
- R2: UDM(s) = M(1::s + 0::δs) + DUM(s) = (1::s + 0::δs) + (s + δs) + DU + DD + DM, by R1. This is UD + M + DD + DM. ∎

(Order of writing: D(U-terms) above means "first U, then D".)

## 4. The relations determine all counts

Let e(w) be the number of paths for w in one of the two systems. We show that e_A(w) = e_B(w) by induction on the length of w.

- *No U in w.* D gives 0 from [0], and M gives [0] + [ ]. So e(w) = 1 if w = M…M with n ≥ 1, and 0 otherwise, in both systems.
- *w does not end in M* (n ≥ 1). Then e(w) = 0: only M reaches [ ].
- *Otherwise* let the last U be followed by D^i M y, so w = x U D^i M y. If i = 0 use R1, if i = 1 use R2: all resulting words are shorter. If i ≥ 2, R3 gives

      x U D^i M y = x D · U D^{i−1} M y + x U D^{i−1} M y − x D U D^{i−2} M y.

  The last two words are shorter than w. The first has the same length and i−1 in place of i, so induction on i finishes.

Both systems use the same relations and have the same initial values, so e_A = e_B. This proves the Theorem, and with it (A) and (B). ∎

## 5. Checks

- `enum.cpp`: direct enumeration, for all S and all n ≤ 13: no difference for 2314/3124 and for 2431/3241 (and n ≤ 11 for 2431 against 3142 and 4132). The published check was n ≤ 10.
- `trans.py`: the slot systems give the numbers 1, 2, 6, 23, 103, 512, 2740 and agree word by word for n ≤ 7. `alg.py`: the recursive form of Section 3 agrees with it for n ≤ 8.
- `oprel.py`: R1–R3 hold state by state in both systems on the states reached in 5 steps.
- `solution.lean`: complete formal proof of (A) and (B).

## 6. A side remark on the stronger board version

Burstein also conjectures versions on Ferrers boards (Conjectures 16 and 17). `extra.py` tests his definition as we read it (separators after each group of equal rows; an occurrence needs its largest value to be at most the length of its last row). There the Destop version fails for small boards: for 231 against 312 on (4,4,4,3), Destop = {3} occurs 2 times against 1; for 2314 against 3124 on (5,5,5,4,4), Destop = {3} occurs 4 times against 3. Since the paper reports a check up to n = 10, we may be misreading a convention, and we make no claim here. The proof above does not use boards.

## 7. Prior art and limits

- Read: arXiv:2610.30975 (all), Section 4 of arXiv:2306.08065v6. The paper of Zhou–Zang–Yan was not opened; its results are quoted from Burstein's Theorem 18.
- Web searches on 25 December 2026 found no earlier proof of (A) or (B). The GitHub search found only two records naming 2610.30975, both about the Burstein–Jones conjecture (2143/3421) as listed by title; the repository search for the paper and some later queries were rate-limited. Zenodo, the Palomar registry and Semantic Scholar could not be reached.
