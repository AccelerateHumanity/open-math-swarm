# 2314 ~ 3124 and 2431 ~ 3241 for descent tops: the last two cases of Burstein's Conjecture 11

**Source.** A. Burstein, *Distribution of sets of descent tops and descent bottoms on restricted permutations*, DMTCS 26:1 (2025) #8, arXiv:2306.08065, Conjecture 11; restated as Conjecture 1.1 of Z.-R. Zhang and H. Zhao, arXiv:2610.30975.

**Statement.** Destop(π) = {π_i : 1 ≤ i < n, π_i > π_{i+1}}. For every n and every S ⊆ [n]:
(A) #{π ∈ S_n(2314) : Destop π = S} = #{π ∈ S_n(3124) : Destop π = S};
(B) #{π ∈ S_n(2431) : Destop π = S} = #{π ∈ S_n(3241) : Destop π = S}.

**Verdict.** Both are proved below. The parallel route A of this project finished first, with a Lean proof accepted by our checker (id own_arXiv_2610_30975_Conjecture_1_1_Burste_868a1e4a), so this run counts as a duplicate; it serves as an independent hand proof and check. With the published cases (Zhou–Zang–Yan: 1423 ~ 2413 and 3142 ~ 3241 ~ 4132; Dong–Liu–Zhao and Zhang–Zhao: 2143 ~ 3421; Zhang–Zhao: 1243 ~ 3412) and the finite check that the five classes and the remaining patterns are pairwise inequivalent (`classes.cpp`: separated at n = 8, not earlier), this gives all of Conjecture 11.

**Credit.** The three relations R1–R3 and the recursive form of the operators were found by the parallel "route A" run of this project. This text re-derives them by hand, proves the link to permutations independently, and checks everything with separate code.

## 1. One statement implies both

Give each value x of a word π of distinct integers a type: **M** if x is a right-to-left maximum; otherwise **D** if the next letter is smaller, **U** if the next letter is larger. (The last letter has type M.) The type word of π lists the types in increasing order of the values.

**Theorem 1.** For each w ∈ {M,D,U}^n, as many π ∈ S_n(2314) as π ∈ S_n(3124) have type word w.

*Theorem 1 ⇒ (A).* Every right-to-left maximum except the last letter is a descent top, and the last letter is the smallest right-to-left maximum. So Destop π = {type D} ∪ ({type M} minus its minimum) is a function of the type word.

*Theorem 1 ⇒ (B).* Complementation x ↦ n+1−x maps S_n(2314) onto S_n(3241) and S_n(3124) onto S_n(2431). A value n+1−x is a descent top of the complement iff x is followed by a larger letter in π, i.e. x has type U (a type M letter is never followed by a larger one). So Destop of the complement is {n+1−x : x of type U}, again a function of the type word. ∎

## 2. Segmented words

A *k-segmented word* is X = (X_1 | … | X_k), k ≥ 0, with nonempty words X_j whose letters are distinct integers. Types: x is M if it is larger than all letters to its right (in all segments); otherwise D if it is the last letter of its segment or is followed in its segment by a smaller letter; otherwise U. (A bar stands for smaller letters already removed.) For k = 1 this is the definition of Section 1.

A *state* is a finite list of integers with k entries, **the first entry belonging to the last segment**; [ ] is the state with k = 0. Write b::t for the list with first entry b and rest t.

**A-objects.** The state is s = (ε_{k−1}, …, ε_1, 0) with ε_j ∈ {0,1}. X is an A-object of state s if
- (A1) the concatenation X_1…X_k avoids 2314;
- (A2) there are no letters b < c < d in this left-to-right order with a bar between c and d;
- (A3) if ε_j = 0 (j < k), each letter of X_j exceeds each letter of X_{j+1}, …, X_k.

**B-objects.** The state is s = (e_k, …, e_1) with e_1 = 0 and 0 ≤ e_{h+1} ≤ e_h + 1. X is a B-object of state s if
- (B1) the concatenation avoids 3124;
- (B2) there are no letters c, b, d in this left-to-right order with b < c < d and a bar between c and b;
- (B3) for 1 ≤ i ≤ h−1−e_h, each letter of X_i exceeds each letter of X_h.

For the state [0] (k = 1) the bar conditions are vacuous: the objects with letter set [n] are S_n(2314), respectively S_n(3124).

**Operators.** For a function φ on states define, in both systems, (Mφ)([ ]) = (Dφ)([ ]) = (Uφ)([ ]) = 0 and, for s ≠ [ ], (Mφ)(s) = φ(s) + φ(tail s). Further:

- System A: D_Aφ([b]) = 0; for t ≠ [ ], D_Aφ(b::t) = b·(φ(1::t) + φ(t)) + D_A(φ∘0)(t), where (φ∘0)(x) = φ(0::x). For s ≠ [ ], U_Aφ(s) = φ(1::s) + φ(s) + D_A(φ∘0)(s).
- System B: D_Bφ([d]) = 0 and D_Bφ(0::t) = 0; for t ≠ [ ], D_Bφ((d+1)::t) = φ(1::t) + φ(0::tail t) + D_B(φ∘inc)(d::tail t), where inc(x) = (x_0+1)::x for x = x_0::… . For s ≠ [ ], U_Bφ(s) = φ(1::s) + φ(0::tail s) + D_B(φ∘inc)(s).

(φ∘0 and φ∘inc are only evaluated at nonempty lists; put inc([ ]) = [1].) All operators are linear. Let φ_0([ ]) = 1 and φ_0(s) = 0 otherwise. For a word w = w_1…w_m put ev_w = w_1(w_2(…w_m(φ_0))).

**Lemma 2.** Let s be a state, w a word of length m, V a set of m integers. The number of objects of state s with letter set V and type word w is ev_w(s), in system A and in system B.

*Proof.* Induction on m. For m = 0 only k = 0 is possible. Let m ≥ 1 and v = min V. If k = 0 there is no object and ev_w([ ]) = 0. Let k ≥ 1, let v lie in X_j = Y v Z, and let X′ be X with the segment X_j replaced by those of the two segments Y, Z that are nonempty. Given j and which of Y, Z are empty, X is recovered from X′. The types of the other letters are the same in X and X′: a last letter of Y was followed by the smaller v and is now last in its segment; being a right-to-left maximum does not depend on v = min V. The type of v is M iff Z = ∅ and j = k; D iff Z = ∅ and j < k; U iff Z ≠ ∅. We show that X is an object of state s iff v's position is *allowed* and X′ is an object of a state s′ determined by s, j and the emptiness of Y, Z.

*System A.* Allowed: j = k or ε_j = 1. The bits of s′: segments X_i, i < j, keep ε_i; Y (if present and not the last segment) gets 1; Z and all X_i with i > j, except the last segment, get 0.

(X ⇒ X′) If j < k and ε_j = 0, then v would exceed the letters of X_{j+1}: impossible; so j is allowed. (A1) is inherited. (A2): the bars of X separate the same letters in X′; if b < c < d violates (A2) in X′ using only the new bar, then v lies between c and d and b c v d is a 2314 in X. (A3) for i < j is inherited. For c in Z or in X_i, i > j, and d in a later segment, c < d would make v, c, d violate (A2) in X; so c > d.

(X′ ⇒ X) (A1): a 2314 in X using v uses it as the letter 1, as b c v d, and then b, c, d violate (A2) in X′. (A2): a violation b < c < d in X not using v is one in X′; if it uses v then b = v, c lies in Z or in a later segment, d in a later segment than c, and c < d contradicts the new bits 0. (A3): for i < j it holds by the kept bits and minimality of v; for i = j < k there is nothing to show as ε_j = 1; for j < i < k even the stronger condition with bit 0 holds.

As lists (last segment first) the new states are:
- M (j = k, Z = ∅): s if Y ≠ ∅, tail s if Y = ∅. This is Mφ.
- D (j < k, Z = ∅, ε_j = 1): (0^{k−1−j}, 1, ε_{j−1}, …, ε_1, 0) if Y ≠ ∅ and (0^{k−1−j}, ε_{j−1}, …, ε_1, 0) if Y = ∅. For s = ε_{k−1}::t these are 1::t and t when j = k−1, and 0::x with x running over the same list for t when j < k−1. This is the recursion for D_A.
- U (Z ≠ ∅): for j = k, 1::s if Y ≠ ∅ and s if Y = ∅; for j < k, the D-states with one more leading 0. This is U_A.

*System B.* Allowed: j ≥ h − e_h for all h > j. Since e_{h+1} ≤ e_h + 1, this is equivalent to the single condition e_k ≥ k − j (void for j = k). The new numbers e: X_i for i < j keeps e_i; Y (if present) gets e_j; Z (if present) gets the number [Y ≠ ∅]; each X_h, h > j, gets the number of segments of X′ from Y on that precede X_h, i.e. [Y ≠ ∅] + [Z ≠ ∅] + h − j − 1. In words: exactly the segments X_i with i < j are constrained against Z and against each X_h, h > j. Again e_1 = 0 and each number is at most one more than its predecessor.

(X ⇒ X′) If j ≤ h−1−e_h for some h > j then v would exceed the letters of X_h: impossible; so j is allowed. (B1) is inherited. (B2): a violation c, b, d in X′ using only the new bar has v between c and b, and c v b d is a 3124 in X. (B3): for pairs of old segments with indices < j, and for pairs X_i, Y with i < j, it is inherited; for c in X_i, i < j, and d in Z or in X_h, h > j, c < d would make c, v, d violate (B2) in X (there is a bar between X_i and X_j).

(X′ ⇒ X) (B1): a 3124 in X using v uses it as the letter 1, as c v b d, and c, b, d violate (B2) in X′. (B2): a violation not using v is one in X′; if it uses v then b = v, c lies in X_i with i < j and d in Z or in a later segment, and c < d contradicts the new (B3). (B3) for the pair (i,h) in X: if h < j it is kept; if h = j it follows from the constraints of X_i against Y and Z and minimality of v; if h > j then allowedness gives i ≤ h−1−e_h < j, and X_i is constrained against X_h in X′.

As lists:
- M (j = k, Z = ∅): s or tail s. This is Mφ.
- D (j < k, Z = ∅, e_k ≥ k − j): (k−j, …, 2, 1, e_j, …, e_1) if Y ≠ ∅ and (k−j−1, …, 1, 0, e_{j−1}, …, e_1) if Y = ∅. For s = (d+1)::t these are 1::t and 0::tail t when j = k−1. When j < k−1 they are inc(x), where x runs over the D-states for the list d::tail t with k−1 entries: the condition e_k ≥ k−j becomes d ≥ (k−1)−j, and the first entry of the list occurs in none of its D-states. This is D_B.
- U (Z ≠ ∅): for j = k, 1::s if Y ≠ ∅ and 0::tail s if Y = ∅; for j < k, (k−j+1, …, 1, e_j, …) and (k−j, …, 1, 0, e_{j−1}, …), which are inc of the D-states. This is U_B.

(The list d::tail t is again a B-state: d+1 ≤ e_{k−1}+1 and e_{k−1} ≤ e_{k−2}+1 give d ≤ e_{k−2}+1.)

Summing the induction hypothesis over the possible (j, Y empty or not, Z empty or not) gives ev_w(s) = (w_1 ev_{w_2…w_m})(s). ∎

So Theorem 1 says ev^A_w([0]) = ev^B_w([0]) for all w.

## 3. The two systems satisfy the same relations

**Lemma 3.** In both systems, for every function φ on lists (products act right to left: UMφ = U(M(φ))):
- (R1) UM = U + D + M
- (R2) UDM = UD + DD + DM + M
- (R3) UDD = DUD + UD − DU.

*Proof.* At [ ] all terms vanish; let s ≠ [ ].

*System A.* From the definition, Dφ(0::s) = D(φ∘0)(s), i.e. (Dφ)∘0 = D(φ∘0), and Dφ(1::s) = φ(1::s) + φ(s) + D(φ∘0)(s) = Uφ(s). Also (Mφ)∘0 = φ∘0 + φ.
(R1) UMφ(s) = Mφ(1::s) + Mφ(s) + D(φ∘0 + φ)(s) = φ(1::s) + φ(s) + Mφ(s) + D(φ∘0)(s) + Dφ(s) = Uφ(s) + Dφ(s) + Mφ(s).
Next, UDφ(s) = Dφ(1::s) + Dφ(s) + D((Dφ)∘0)(s), so
 (∗) UDφ = Uφ + Dφ + DD(φ∘0).
(R2) By (∗) for Mφ and (R1), UDMφ = (Uφ + Dφ + Mφ) + DMφ + DD(φ∘0) + DDφ, and by (∗) this is UDφ + DDφ + DMφ + Mφ.
(R3) By (∗) for Dφ, UDDφ = UDφ + DDφ + DDD(φ∘0). Applying D to (∗), DUDφ = DUφ + DDφ + DDD(φ∘0). Subtract.

*System B.* Put Eφ(s) = φ(1::s) + φ(0::tail s). From the definition, for s ≠ [ ]: Dφ(1::s) = Eφ(s) (the remaining term is D_B at a list with first entry 0), Dφ(0::x) = 0, and Dφ(inc(s)) = Eφ(s) + D(φ∘inc)(s) = Uφ(s) (with s = x_0::x′, inc(s) = (x_0+1)::s and the recursion continues with x_0::tail s = s). So (Dφ)∘inc = Uφ, and (Mφ)∘inc = φ∘inc + φ.
(R1) E(Mφ)(s) = φ(1::s) + φ(s) + φ(0::tail s) + φ(tail s) = Eφ(s) + Mφ(s), so UMφ = Eφ + Mφ + D(φ∘inc) + Dφ = Uφ + Mφ + Dφ.
Next, E(Dφ)(s) = Dφ(1::s) + Dφ(0::tail s) = Eφ(s), so
 (∗∗) UDφ = Eφ + DUφ.
(R2) UDMφ = E(Mφ) + D(UMφ) = Eφ + Mφ + DUφ + DDφ + DMφ = UDφ + Mφ + DDφ + DMφ.
(R3) UDDφ = E(Dφ) + DUDφ = Eφ + DUDφ = UDφ − DUφ + DUDφ. ∎

## 4. The relations determine all counts

**Proposition 4.** ev^A_w([0]) = ev^B_w([0]) for every w.

*Proof.* Induction on the length of w; for fixed length, on the length i of the block of D's following the last U.

(a) w has no U. In both systems Dφ([0]) = 0 for all φ, Mφ([0]) = φ([0]) + φ([ ]), and ev_w([ ]) is 1 for empty w and 0 otherwise. So both values are determined by the same recursion.

(b) w ends with U or D. Then ev_w = 0 in both systems, as Dφ_0 = Uφ_0 = 0: by the definitions φ_0 is only evaluated at nonempty lists (for D_A at t ≠ [ ]).

(c) Otherwise w = x U D^i M y with no U in y. The operators are linear, so relations may be applied inside a word.
- i = 0: (R1) writes ev_w as a sum of values for three shorter words.
- i = 1: (R2) writes ev_w as a sum of values for four shorter words.
- i ≥ 2: by (R3), ev_w = ev(x D U D^{i−1} M y) + ev(x U D^{i−1} M y) − ev(x D U D^{i−2} M y). The first word has the length of w and i−1 letters D after its last U; the other two are shorter.
The formulas are the same in both systems, so the induction hypothesis applies. ∎

Proposition 4 and Lemma 2 give Theorem 1, hence (A) and (B). ∎

**Extra information from the proof.** Theorem 1 is finer than the conjecture: (Destop, set of right-to-left maxima) is equidistributed on 2314- and 3124-avoiders, and, after complementation, (Destop, set of right-to-left minima) on 2431- and 3241-avoiders.

## 5. Verification code

- `verify.py`: Lemma 2 straight from the definition of the objects, for all states reached in ≤ 4 steps and ≤ 5 letters; Lemma 3 as identities of formal sums on all states reached in ≤ 6 steps; Theorem 1, (A), (B) and the agreement of S_n with the transfer count by brute force for n ≤ 8.
- `words.py`: Proposition 4 for all words of length ≤ 10.
- `classes.cpp`: Destop distributions of all 24 patterns for n ≤ 10. The classes are the five of the conjecture for 8 ≤ n ≤ 10; for n ≤ 7 one still sees {1243, 3412, 4123} and {1432, 4312}.

All pass. They are checks only; the proof does not use them, except that the non-equivalences in the full Conjecture 11 are such a finite computation.

## 6. What remains uncertain

- Prior art: PR 55473 of lefttosolve2/open-math-agents (on arXiv:2306.08065) was read; it formalizes only Burstein's published length-3 theorem 231 ~ 312. arXiv full texts of 2306.08065, 2610.30975 and web searches show no earlier proof. GitHub search was partly rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be opened; the paper of Zhou, Zang and Yan was not opened (its results are quoted from 2306.08065 and 2610.30975).
- Burstein's Conjectures 16 and 17 (231⊕σ ~ 312⊕σ for general σ, shape version) are not addressed.

## References
1. A. Burstein, arXiv:2306.08065. 2. Z.-R. Zhang, H. Zhao, arXiv:2610.30975. 3. Y. Dong, L. L. Liu, T. Zhao, arXiv:2610.01077. 4. R. D. P. Zhou, Y. Zang, S. H. F. Yan, J. Combin. Theory Ser. A 204 (2024) 105863.
