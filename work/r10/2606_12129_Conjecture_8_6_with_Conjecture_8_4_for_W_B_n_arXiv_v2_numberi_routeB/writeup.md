# Middle orders on B_n: Conjecture 8.4 (for W = B_n) and Conjecture 8.6 of arXiv:2606.12129v2

**Source.** L. Schwob, *Middle orders: all distributive lattices between weak and Bruhat*, arXiv:2606.12129v2,
Conjectures 8.4 and 8.6, Definition 8.3 (sorting orders on quotients).

**Statements.** A *middle order* on W (or on the set ^JW of minimal representatives of W_J\W) is a distributive
lattice order containing the right weak order and contained in the Bruhat order.

* (8.4 for B_n) For n >= 3 every middle order on B_n is the product of a middle order on W_J and one on ^JW,
  under w = w_J . ^Jw, for some maximal parabolic W_J.
* (8.6) For J = S \ {s_k} in B_n every middle order on ^JW is one of the two distributive sorting orders of the words
  (i) pi_{k,1}...pi_{k,k}, pi_{k,i} = k k+1 ... n ... i+1 i, and (ii) omega_{k,1} omega_{k+1,2} ... omega_{n-1,n-k} omega_{n,1} ... omega_{n,k},
  omega_{j,i} = j j-1 ... i.

**Verdict.** Both are proved below: 8.6 for all n >= 2 by hand (Theorem A), 8.4 for B_n, n >= 4, by hand from three inputs
(Theorem B): the type A classification (Theorem 4.13 and Proposition 3.8 of the paper), standard facts on Coxeter groups,
and the case n = 3, which is a finite computation (already in the paper; repeated here with `middle_enum.py`).
Note that Theorem 4.13 itself uses one SAT computation in S_5 (Proposition 4.5 of the paper).

## 0. Conventions

Elements of B_n are words w = w_1...w_n of signed values, absolute values 1..n; w_{-i} = -w_i. Right multiplication acts on
positions. t_0 changes the sign of w_1, t_i (1<=i<n) swaps w_i, w_{i+1}. The paper's s_i is t_{n-i}. Put m = n-k; so J = S\{t_m}, 0<=m<=n-1.
Length: l(w) = #{i<j: w_i>w_j} + #{i<=j : w_i+w_j<0}. t_i (i>=1) goes up iff w_i<w_{i+1}; t_0 goes up iff w_1>0.
Reflections: swap of positions p<q; negated swap (w_p,w_q)->(-w_q,-w_p); sign change at p. Their roots are e_p-e_q, e_p+e_q, e_p.

(0.1) *A negated swap with w_p, w_q both positive raises the length by at least 3*: the number of negative letters rises by 2, the pair sum changes sign,
w_p<w_q iff -w_q<-w_p, and all other contributions are nondecreasing. A swap w_p<w_q is a Bruhat cover iff no letter strictly between the positions has
value in (w_p,w_q). A sign change at p of a positive letter is a cover iff no letter at positions <p has absolute value <w_p; otherwise the length rises by at least 3.

(0.2) *Common covers.* If vr and vr' (r != r' reflections) have a common cover w = v r a = v r' b then ab = rr' and the roots of a, b lie in the span of the roots of r, r'.
 - If r, r' have disjoint sets of positions and are not both sign changes, this span contains only the two roots, so w = v r r' (or w=v).
 - If r, r' are swaps or negated swaps with exactly one common position, the span contains three positive roots, so w is v r r' or v r' r (or v).

**Class words.** For fixed m call values of absolute value <=m *zeros* (0), values >m *plus* (+), values <-m *minus* (-). The class word c(w) in {-,0,+}^n determines
the coset W_J w. In ^JW, zeros are 1..m in increasing order from left to right, and the plus letters of the word w_{-n}..w_{-1}w_1..w_n are m+1..n from left to right. So if there are r minus letters they are,
from left to right, -(m+r),...,-(m+1), and the plus letters are m+r+1,...,n in increasing order. We identify ^JW with the words having m zeros and k = n-m letters +/-. The minimal one is 0^m +^k.
Weak covers in ^JW: 0+ -> +0, -+ -> +-, -0 -> 0-, and first letter + -> -.

**Lemma 1.** Let L be a middle order on X = W or X = ^JW. Then L is graded by l, its covers are Bruhat covers, and all weak covers are covers of L. Write E(L) for the set of covers.
(Rhombus) If a != b both cover u in L, there is exactly one w covering both a and b in L (w = a v b); dually for lower covers.
*Proof.* Every w in X lies on a weak chain from bottom to top with length steps 1; such steps are covers in L, as L is inside Bruhat order. Finite distributive lattices are graded, so the rank is l. The rhombus property is Prop. 4.1 of the paper;
uniqueness: a cover of both a and b is >= a v b and of the same rank. []

**Lemma 2 (cosets).** Let K be a subset of S and x minimal in xW_K. Then for a middle order L on W, the restriction of L to xW_K is a middle order on W_K (via u -> xu).
*Proof.* The projection W -> W^K is monotone for Bruhat order, so the Bruhat interval [x, x w_0(K)] is contained in xW_K, and xW_K is the weak interval between the same elements. Hence xW_K = [x, xw_0(K)]_L, a distributive lattice.
It contains the weak order of W_K, and its covers are pairs (xu, xut) with t a reflection in W_K, l(xut)=l(xu)+1, i.e. l(ut)=l(u)+1: Bruhat covers of W_K. []

Uses: K = S\{t_{n-1}}: the words with fixed last letter c; L gives a middle order L_c on B_{n-1}, realised on signed words with absolute values [n]\{|c|}.
K = S\{t_0}: the words with fixed *set* A of letters; L gives a middle order on S_n (relabel A increasingly).

**Lemma 3.** Let r be a reflection, t a simple reflection of W acting on positions disjoint from those of r, not both sign changes, (v,vr) a Bruhat cover, L a middle order on W or on ^JW (with v,vr,vt,vrt in it). Then (vt,vrt) is a cover and (v,vr) in E(L) iff (vt,vrt) in E(L).
*Proof.* t only permutes letters on the same side of (or between) the positions of r in w_{-n}..w_n, so l(vrt)-l(vt)=1, and l(vt)-l(v)=l(vrt)-l(vr)=+-1. By symmetry assume +1. (v,vt) and (vr,vrt) are weak covers, so they are in E(L). By (0.2) vrt is the only common upper cover of vr and vt, and v is their only common lower cover. If (v,vr) is in E(L), then vr and vt cover v, their join is vrt, and (vt,vrt) is in E(L).
If (vt,vrt) is in E(L), then vrt covers vr and vt, their meet is v, and (v,vr) is in E(L). []

## 1. The two orders N_+ and N_-

Let c be a class word with r minus letters. Number the k nonzero letters: i=1..r are the minus letters from *right to left*, i=r+1..k are the plus letters from *left to right*. Define x(c) in N^k by

* N_+: for a minus, x_i = m+i+(number of zeros to its left); for a plus, x_i = number of non-plus letters to its right.
* N_-: for a minus at position p, x_i = m+p; for a plus, x_i = number of zeros to its right.

**Proposition 1.** c -> x(c) is a bijection from ^JW to the set of x with 0<=x_i<=top_i and [x_i >= v => x_{i-1} >= f_i(v)] (i>=2, v>=1), where
for N_+: top_i = 2m+i, f_i(v)=v if v<=m+i-1 and v-1 otherwise; for N_-: top_i = 2m+k-i+1, f_i(v)=v if v<=m, v+1 otherwise. Also l = sum x_i.
Componentwise comparison of x is a middle order. The covers of N_+ are the weak covers and all covers  B: -+^j0 -> 0+^j- (j>=1); those of N_- are the weak covers and all covers A: 0-^j+ -> +-^j0 (j>=1).

*Proof.* N_+: r is recovered as the number of i with x_i>=m+i. The numbers x_i for plus letters, weakly decreasing in [0,m+r], encode the shuffle of plus and non-plus letters, and the numbers x_i-(m+i) for minus letters, weakly decreasing in [0,m], encode the shuffle of - and 0. The condition with f_i says exactly this: x_i<=m+i-1 gives x_{i-1}>=x_i; x_i>=m+i gives x_{i-1}>=x_i-1>=m+i-1, i.e. i-1 is a minus and the numbers of zeros decrease weakly.
N_-: r is the number of i with x_i>=m+1; minus positions strictly decrease with i, zeros and plus letters are then shuffled arbitrarily. The upper bound p<=n-i+1 is automatic.
These sets are closed under componentwise max and min (f_i monotone), hence distributive lattices, graded by sum x_i, a cover raising one x_i by one.
Weak covers raise exactly one coordinate by one: 0+ -> +0 raises x of the plus; -+ -> +- raises x of the plus in N_+ and of the minus in N_-; -0 -> 0- raises x of the minus (in N_+ zeros to the left; plus letters to the left still see one non-plus letter each); first letter + -> - is i=r+1, with x_i = m+r -> m+r+1 in N_+, and m -> m+1 in N_-; nothing else changes. So l = sum x_i.
Conversely let x_i be raised by one inside the set. N_+: for a plus, x_{i-1}>x_i (if i-1 is a plus) so the letter directly to its left is not a plus, and the change is a weak swap; from m+i-1 to m+i: here i=r+1 and all non-plus letters are to the right, so it is the first letter: weak. For a minus: the next zero to the right is not separated from it by a minus (those have strictly more zeros to the left), so the move is -+^j0 -> 0+^j-, j>=0; the coordinates of the plus letters in between are unchanged.
N_-: a plus with x_i<m moves over the next zero to the left; no plus is in between; the move is 0-^j+ -> +-^j0, j>=0. From m to m+1: i=r+1, x_{i-1}>=m+2, so the first letter is not a minus, and it is not a zero as x_i=m; so it is the plus, and the move is weak. A minus moving one position to the right: position p+1 is not occupied by a minus, weak.
All these are Bruhat covers (length +1, a reflection), so both orders lie between weak and Bruhat. []

If m=0 or k=1 there are no covers A, B and N_+ = N_-. If m>=1 and k>=2, N_+ != N_- (0-+ -> +-0 in some context).

## 2. At most two middle orders on ^JW

**Lemma 4.** The non-weak Bruhat covers inside ^JW are exactly the covers A: 0-^j+ -> +-^j0 and B: -+^j0 -> 0+^j- with j>=1 (in any context w1...w3).
*Proof.* Let v -> vr be a cover in ^JW. The class words differ. *Swap* of a<b at p<q: the classes of a, b differ. (0,+): a zero or plus letter in between would have value in (a,b) (zeros after a are bigger, plus letters before b smaller), so only minus letters are in between: type A or weak. (-,0): similarly minus letters after a are in (a,b), and zeros before b too: type B or weak. (-,+): any letter in between has value in (a,b): weak.
*Sign change* at p of a>0: a zero gives the same class word, so a is a plus. Zeros, minus letters and earlier plus letters all have absolute value <a; so p=1: weak.
*Negated swap* (a,b)->(-b,-a) with a+b>0: by (0.1) a, b have opposite signs. Zeros are positive in ^JW, so one letter is a minus; a+b>0 forces the other to be a plus; then the class word does not change. []

Let M be a middle order on ^JW. Write A(w1,j,w3) for "w1 0-^j+ w3 -> w1 +-^j0 w3 is in E(M)", B(w1,j,w3) likewise.

**Lemma 5.** (1) Exactly one of A(w1,1,w3), B(w1,1,w3) holds. (2) A(w1,j,w3) and B(w1,j,w3) do not change under weak moves inside w1 (including the change of the first letter) or inside w3.
(3) A(w1 -,j,w3) <=> A(w1,j+1,w3) <=> A(w1,j,- w3). (4) B(w1 +,j,w3) <=> B(w1,j+1,w3) <=> B(w1,j,+ w3). (5) A(w1 0,1,w3) <=> A(w1,1,0 w3).

*Proof.* Contexts w1, w3 are left out when they do not matter.
(1) -0+ is covered weakly by 0-+ and -+0. By (0.2) their common upper covers are among 0+- and +-0, and both are. 0-+ -> 0+- and -+0 -> +-0 are weak. So M has 0-+ -> +-0 (then the join is +-0) or -+0 -> 0+- (the join is 0+-), and not both, as the join is unique.
(2) Lemma 3 (r is a swap, so the exception does not occur).
(3) First equivalence. u = -0-^j+ has the upper covers -+-^j0 (A) and 0-^{j+1}+ (weak). The candidates of (0.2) for a common upper cover are T = +-^{j+1}0 and 0+-^j-; the latter is obtained from 0--^j+ by swapping - and + over j>=1 minus letters, not a cover (Lemma 4). So the first edge in M implies 0-^{j+1}+ -> T in M.
Conversely T has the lower covers 0-^{j+1}+ (by A) and -+-^j0 (weak); the candidates for a common lower cover are u and 0+-^j-, the latter obtained from -+-^j0 by swapping - and 0, which raises the length. So u -> -+-^j0 is in M.
Second equivalence. u = 0-^{j+1}+ has the upper covers +-^{j+1}0 (A) and 0-^j+- (weak); candidates T = +-^j0- and --^j+0 (from 0-^j+- by exchanging the first and last letter, which lowers the length). So 0-^j+- -> T is in M. Conversely T has the lower covers 0-^j+- (A) and +-^{j+1}0 (weak); candidates u and --^j+0, which is obtained from +-^{j+1}0 = +-^j-0 by swapping + and - over j>=1 minus letters, not a cover. So u -> +-^{j+1}0 is in M.
(4) Reversing a segment and exchanging + and - preserves swaps, their direction and the covering condition, and exchanges types A and B; so this is (3) read in the mirror.
(5) Write AL: 00-+ -> 0+-0, AR: 0-+0 -> +-00, BL: 0-+0 -> 00+-, BR: -+00 -> 0+-0. By (1) AL xor BL, AR xor BR.
AR and BL cannot both be in M: both start at 0-+0, use disjoint pairs of positions, and the only candidate for a common upper cover is +00-, of length 3 more than 0-+0 (inside these four positions: 5 against 2).
AL and BR cannot both be in M: both end at 0+-0 (inversions 3), and the only candidate for a common lower cover is -00+ (inversions 0). If AL held without AR, then AL and BR would hold; if AR held without AL, then AR and BL would hold. Both are impossible, hence AL <=> AR. []

**Theorem A.** For n>=2 and J = S\{s_k}, the middle orders on ^JW are exactly N_+ and N_- (equal if k=1 or k=n).
*Proof.* If m=0 or k=1 there are no non-weak covers (Lemma 4), so a middle order has exactly the weak covers and equals N_+ = N_-. Let m>=1, k>=2. By Lemma 5 (3),(4),(1),(5) a letter -, + or 0 can be carried across the triple: for z = - by (3); for z = +, A(w1 +,1,w3) <=> not B(w1 +,1,w3) <=> not B(w1,1,+ w3) <=> A(w1,1,+ w3); for z = 0 by (5).
Carry all letters of w3 to the left; then w1 is a word with m-1 zeros and k-2 letters +/-, and weak moves (2) bring it to 0^{m-1}+^{k-2}. So all statements A(w1,1,w3) are equivalent. By (1) all B(w1,1,w3) are equivalent to their negation. By (3) and (4) every A(w1,j,w3), B(w1,j,w3) is equivalent to one with j=1.
So by Lemma 4 E(M) is the set of weak covers together with all covers A, or together with all covers B. By Proposition 1 M = N_- or M = N_+; both are middle orders. []

## 3. N_+ and N_- are the sorting orders of the words (i) and (ii)

In our letters word (i) is the concatenation of blocks j=1..k: `m, m-1, ..., 1, 0, 1, ..., n-j` and word (ii) is: phase 1, blocks j=1..m: `m-j+1, ..., n-j`, then phase 2, blocks i=1..k: `0, 1, ..., n-i`.

For each w in ^JW define a set S(w) of positions of the word.
* Word (i), order N_+: S(w) = {phi(i,v): 1<=v<=x_i(w)}, where phi(i,v) is: for v<i, the letter m+i-v in the right part (after 0) of block v; for i<=v<=m+i, the letter m+i-v in the left part (or the 0) of block i; for v = m+i+h, 1<=h<=m, the letter h in the right part of block i. phi is a bijection onto the positions (block j: left part and 0 from i=j; right letters 1..m from i=j; right letters m+l, 1<=l<=k-j, from (j+l,j)).
* Word (ii), order N_-: write r for the number of minus letters, u for w with its minus letters deleted, v0 = +^r u. S(w) consists, in phase 1, of the first g_j letters of block j, where g_j = number of plus letters of v0 to the left of its j-th zero counted from the right, and in phase 2 of the first p_i letters of block i for i=1..r, where p_i is the position of the i-th minus from the right.

**Lemma 6.** (a) S is injective, |S(w)| = l(w), and w <= w' in N_+ (resp. N_-) iff S(w) is contained in S(w'). (b) If w != id and the last element of S(w) carries the letter a, then w t_a is covered weakly by w and S(w t_a) is S(w) without its last element. Hence the product of the letters of S(w) is w. (c) In (b), if P is the last position in S(w t_a) (P = 0 if this set is empty) and Q is the last position of S(w), then no position strictly between P and Q carries the letter a.

*Proof.* (a) is clear for (i). For (ii): the p_i with i<=r and the numbers g_j together are equivalent to x: g_j = number of i with x_i>=j, for 1<=j<=m (a minus has x_i>=m+1 and counts as one of the r plus letters at the front of v0), and p_i=max(0,x_i-m).
(b),(c) for (ii). *Last element in phase 2*, block r, letter p_r-1. If p_r>1, w = (w t_{p_r-1}) t_{p_r-1} moves the leftmost minus one step right (the letter to its left is not a minus), and P is in the same block, whose letters are distinct. If p_r=1 the letter is 0, the first letter is this minus, w t_0 has it changed to a plus, and v0 is unchanged; the previous letter 0 of the word is the first position of block r-1, which is in S(w t_0) since p_{r-1}>=2 (for r=1 there is no earlier 0). *Last element in phase 1*, block j, r=0: the j-th zero from the right has just passed its g_j-th plus and g_{j+1}=0, so before the zero there are m-j zeros and g_j plus letters; its position is m-j+g_j+1, the letter is a = m-j+g_j. The letter to its left is a plus, as g_{j+1}<g_j. If g_j>1, P is in the same block. If g_j=1, a = m-j+1, which does not occur in blocks 1..j-1 (letters >= m-j+2).
(b),(c) for (i). Let j be the last block that meets S(w). As block j+1 is not met, x_i<=j for i>j.
*Case 1: x_i=j for some i>j;* let i be the largest one. The last element of S(w) is phi(i,j), letter m+i-j >= m+1. Particle i is a plus (x_i = j < m+i) with j non-plus letters and k-i plus letters to its right, so its position is n-j-(k-i) = m+i-j. Its right neighbour is not a plus because x_{i+1}<j. So w t_a, a=m+i-j, is a weak lower cover with x_i one smaller. Also x_j>=x_i=j or j is a minus, and phi(j,j) (the letter m, or 0 if m=0, at the beginning of block j) is in S(w t_a), so P is in block j; the letter a occurs only once in block j.
*Case 2: x_i<j for all i>j.* Then x_j=v>=j and the last element is phi(j,v).
 v<=m+j-1: particle j is a plus with v non-plus and k-j plus letters to its right, position m+j-v, letter a=m+j-v>=1, right neighbour not a plus as x_{j+1}<j<=v: weak. If v>j then phi(j,j) is in S(w t_a) and a does not occur between it and phi(j,v). If v=j: a=m; for j=1 no position is earlier. For j>=2 the last earlier occurrence of m is in the right part of block j-1, and phi(j,j-1), the letter m+1 in the right part of block j-1, is in S(w t_a) and is later.
 v=m+j: particle j is a minus with no zeros to its left; a plus i to its left would have j minus letters to its right, x_i>=j, excluded; so it is the first letter, a=0: weak. If m>=1, phi(j,j) is in block j, which contains 0 once. If m=0: v=j; for j=1 nothing is earlier; for j>=2 the last earlier 0 is the first letter of block j-1, and phi(j,j-1) is later.
 v=m+j+h, h>=1: again no plus is to the left of particle j, and it is the leftmost minus, so it is at position h+1 with a zero to its left: a=h, weak. phi(j,v-1) is in S(w t_a) and is after the letter h of the left part of block j. []

**Proposition 2.** S(w) is the lexicographically first reduced subword for w. Hence N_+ and N_- are the sorting orders of the words (i) and (ii), and both sorting orders are distributive.
*Proof.* Let R(w) be the lexicographically first set of positions of a reduced word for w (compared as increasing sequences of the same length). Suppose R(w) != S(w) with l(w) minimal; w != id. Let R(w) = R' u {p}, p its maximum, with letter b. Then R' is a reduced word of u = w t_b, and it is the first one (otherwise R(w) could be improved), so u is a weak lower cover of w, u is in ^JW, and R' = R(u) = S(u). By Lemma 6(a) S(w) = S(u) u {p'}, because N contains the weak order. R(w) is lexicographically smaller than S(w) = S(u) u {p'}, and p > max S(u), so p < p'. So p' = max S(w), and by Lemma 6(b) u = w t_a with a the letter of p'. So t_a = t_b, and p with max S(u) < p < p' has letter a: contradiction with Lemma 6(c). The last claim is Definition 8.3 of the paper together with Lemma 6(a) and Proposition 1. []

Theorem A and Proposition 2 prove **Conjecture 8.6** for all n>=2 (n=1 is trivial).

## 4. Splitting

"L *splits at m*" means: L is the product of its restrictions to W_J and ^JW under w = w_J . ^Jw, J = S\{t_m}. In terms of words, w_J is given by the *inner words* of w: the sequence of the zeros of w, and the sequence of the plus letters of w_{-n}...w_n.

**Lemma 7 (criterion).** Let L be a middle order on W and J a subset of S. Assume that for every q in ^JW with a unique weak lower cover x, and every s in J, one of the following holds: s is not <=_L q, or (x,sx) is in E(L). Then L = L|W_J x L|^JW.
*Proof.* Claim: s is not <=_L q for all q in ^JW, s in J. Take a counterexample with l(q) minimal; q != id. If q has two weak lower covers q1, q2 (they are in ^JW), then q = q1 v q2, and as s is an atom of a distributive lattice, s<=q1 or s<=q2: contradiction. So q has a unique weak lower cover x, and s is not <= x. As q covers x and s<=q, q = x v s. By hypothesis sx covers x in L; s is a prefix of sx, so s <=_L sx, hence sx = x v s = q. But sx is not in ^JW. Contradiction.
Let z be the longest element of ^JW and a = w_0(J). ^JW = [id,z]_R is contained in [id,z]_L; an element below z in L has no left descent in J by the claim, so [id,z]_L = ^JW. By Lemma 2 [id,a]_L = W_J. a ^ z lies in W_J and ^JW, so a ^ z = id, and l(a)+l(z)=l(w_0), so a v z = w_0. So a, z are complements in the distributive lattice L, and w -> (w^a, w^z) is an isomorphism L -> [id,a] x [id,z] = L|W_J x L|^JW.
It remains to see w^a = w_J and w^z = ^Jw. w_J is a prefix of w, so w_J <=_L w^a and l(w_J) <= l(w^a). Both maps w -> (w^a,w^z) and w -> (w_J,^Jw) are bijections W -> W_J x ^JW, so the sums over W of l(w^a) and of l(w_J) agree. So l(w^a)=l(w_J) and w^a = w_J for all w. Then l(w^z) = l(w)-l(w_J) = l(^Jw). w^z <= w in Bruhat order and the projection w -> ^Jw is monotone and fixes w^z, so w^z <= ^Jw, and by equal length w^z = ^Jw. []

**Lemma 8 (uniqueness).** For r>=2 a middle order on B_r splits at at most one m.
*Proof.* Let L split along J = S\{s} and J' = S\{s'}, s != s', a = w_0(J), a' = w_0(J'), z, z' the complements as above. An atom below z is not in J, so it is s; an atom below z' is s'. So z ^ z' = id, a v a' = w_0, and l(a)+l(a')-l(a^a') = l(w_0). a^a' lies in W_{J n J'} and is >= its longest element, so a^a' = w_0(J n J'). So the positive roots of W_J and W_J' together are all positive roots. But the highest root has full support. []

**Lemma 9 (restriction).** Let L be a middle order on B_r, r>=2, with values in a set V of r absolute values, that splits with set of zeros M (a proper initial segment of V). Let c be a signed value, |c| in V, and suppose M\{|c|} != V\{|c|}. Then L_c splits with set of zeros M\{|c|}.
*Proof.* L compares class words and inner words separately. On the words with last letter c, the last letter of the class word is fixed, and so is the last or first letter of one inner word. So the restricted order compares the class words without last letter, and the inner words without this letter, separately; this is the product decomposition for M\{|c|}. []

**Remark (inner moves).** If L splits with zeros M, then an edge w -> w' of W where w' arises from w by swapping two letters a<b of the same class (0, + or -), all letters strictly between them being of other classes, is in E(L); so is the change of sign of a zero of absolute value 1 if it is the first zero of w; and the negated swap of a minus -v and a plus v' > v if v, v' are adjacent among the plus letters of w_{-n}..w_n. In each case the class word is unchanged and the inner word changes by a weak cover of W_J. (That these are Bruhat covers is part of the hypothesis "edge".)

## 5. Conjecture 8.4 for B_n

**Theorem B.** For n>=3 every middle order on B_n splits at exactly one m.

*n=3*: finite computation. The rhombus property alone (Lemma 1) leaves 8 sets of covers; all are distributive lattices, and they split at m=0 (2), m=1 (2), m=2 (4). (`middle_enum.py 3`; same number 8 in Table 2 of the paper. For n=4 the program gives 25, all split, also as in Table 2.)

*Induction step*, n>=4, assume the theorem for n-1. Let L be a middle order on B_n. For each c in {+-1,...,+-n} L_c is a middle order on B_{n-1} with values [n]\{|c|}; let M_c, a proper initial segment of [n]\{|c|}, be its unique set of zeros.

**Step 1.** *There is m in [0,n-1] with M_c = [m]\{|c|} for all |c|<n, and for |c|=n too if m<n-1.*
Let |c| != |c'|. The words with last two letters c',c and those with last two letters c,c' correspond by the weak move t_{n-1}. By Lemma 3 (reflections with positions <=n-2; t_{n-1} is a swap) L induces the same middle order on B_{n-2} on both cosets. By Lemma 9 and Lemma 8 (n-2>=2):
 (*) M_c\{|c'|} = M_{c'}\{|c|} if both sets differ from [n]\{|c|,|c'|}.
If |c|,|c'|<n the condition holds, since M_c does not contain n (it is a proper initial segment of a set with maximum n). There are at least three absolute values <n. For c and -c: M_c and M_{-c} agree outside |c'| for at least two different |c'|, so M_c = M_{-c} =: M_a, a=|c|. Let M be the union of the M_a, a<n. If y in M_b, y != a, then y in M_b\{a} = M_a\{b}; so M\{a} = M_a. M is an initial segment: for y in M, y'<y choose a<n different from y, y'; then y in M_a, so y' in M_a. n is not in M. So M=[m], m<=n-1.
Let |c|=n and m<n-1. For a = 1, 2 (a<=n-2): M_a\{n} = [m]\{a} is not [n-1]\{a}, as n-1 is missing; M_c\{a} does not contain n-1. So by (*) M_c\{a} = [m]\{a} for a=1,2, so M_c=[m].

**Step 2.** *L splits at m.* Put k=n-m and use Lemma 7. The elements q of ^JW with a unique weak lower cover x are those with exactly one descent (first letter -, or one place where a letter is followed by a smaller class): the class words
0^a+^b-^c0^d+^e (c>=1, a+b>=1), -^c0^d+^e (c>=1), 0^a+^b0^d+^e (b,d>=1).

*(2a) q ends in +* (e>=1). Then the last letter of q is n and q lies in the parabolic subgroup of words ending in n. If k=1, q=id: excluded. If k>=2, then m<n-1 and L_n splits with zeros [m]. If s<=_L q with s in J then s also lies in this subgroup; the inner words of q are trivial and those of s are not, so s is not <=_L q.

*(2b) e=0.* The list of x is:
 (a) 0^a+^{b-1} -+ -^{c-1}0^d  (b,c>=1, a+d=m, b+c=k);
 (b) 0^{a-1} -0 -^{k-1}0^d  (a>=1, a+d=m);
 (c) + -^{k-1}0^m;
 (d) 0^a+^{k-1}0+0^{d-1}  (d>=1, a+d=m).
We show (x,sx) in E(L) for s in J. sx arises from x by exchanging the values i, i+1 (and -i,-(i+1)) with both of the same class up to sign, or by 1 -> -1. It is always a Bruhat cover, since x is in ^JW and s in J, and it is an inner move in the sense of the Remark.
If it is weak there is nothing to do. If it does not involve position n, it lies in the coset of words with last letter c = last letter of x. If |c|<n or m<n-1, then L_c splits with zeros [m]\{|c|} and the edge is in E(L) by the Remark. If |c|=n and m=n-1, then k=1, and x is 0^m+ = id, all (id,s) are weak.
So let the edge be not weak and involve position n.

 *Swaps of a zero, plus or minus with the last letter.* In (a)-(d) the edge is a swap of two letters y<y' of the same class, over a nonempty set D of letters, all of other classes [zeros are 1..m in order, plus letters in order, minus letters in order; y,y' are neighbours in the inner word]. All words with the same set of letters as x form a coset of S_n. By Theorem 4.13 and Proposition 3.8 of the paper there is for the pair (y,y') an interval I containing both (depending on L and the letter set) such that a swap of y and y' that is a Bruhat cover is in E(L) iff no letter between them has its value in I. So it is enough to show for each single d in D that d is not in I. For this take a word on the same letters, ending in ... y d y' c', with c' a letter different from y,d,y'; if m=n-1 choose |c'| != n, which is possible: then the only letter of absolute value n is d. This exists since n>=4. The swap of y and y' over d is a Bruhat cover [in ^JW-order terms: d is not between y and y' because x -> sx is a cover]. L_{c'} splits with zeros [m]\{|c'|}, so by the Remark the swap is in E(L). Hence d is not in I.

 *Sign change at position n.* Then the last letter of x is 1, the first zero, so m=1. Claim S1: for m=1 (so m<n-1) and every arrangement z of letters with absolute values 2..n, (z1 -> z(-1)) is in E(L). By Lemma 3 (t a swap of positions <=n-1, r the sign change at n) the letters of z may be permuted; so let z = z'v with |v|=3 (n>=4). L_v splits with zeros [1], so z' 1 v -> z' (-1) v is in E(L) by the Remark.
 If v>0: z'1v has in L the upper covers z'(-1)v and (weak) z'v1. Both differ from z'1v by elements of the reflection group B_2 on positions n-1,n, and so do their common upper covers; in that B_2 the candidates (same parity as z'1v, bigger, not the longest element z'(-1)(-v), whose length is at least 4 more) are z'v(-1) and z'(-v)1. The second arises from z'v1 by a sign change at n-1, and z' contains +-2, so it is not a cover (0.1). So the join is z'v(-1), and z'v1 -> z'v(-1) is in E(L).
 If v<0: T = z'(-1)v has in L the lower covers z'1v and (weak) z'v(-1). The candidates for a common lower cover are z'v1 and z'(-v)(-1) (and z'1(-v), at least 4 shorter than T). z'(-v)(-1) -> z'v(-1) is a sign change over +-2, not a cover. So the meet is z'v1 and z'v1 -> z'v(-1) is in E(L).

 *Negated swaps involving position n.* The letters are -(m+r) (the first minus) and m+r+1 (the first plus), and one of them is the last letter. If the last letter is the first plus, it is the only plus, and x in (a) with b=c=1, d=0: x = 0^m-+ (in (c): x=+, n=1; in (d): no minus). If the last letter is the first (leftmost) minus, it is the only minus. (a) and (b) end in - only if they contain a second minus further left; (c) then has k=2, m=0, n=2: excluded; (d) has no minus. So the only case is k=2, m=n-2, x = 1 2 ... m -(n-1) n and sx = 1 2 ... m -n n-1.
 Let w' be an arrangement of 2,...,m (nonempty, m>=2). L_{-1} splits with zeros [m]\{1}, so by the Remark
 B = w' -(n-1) n -1  ->  D = w' -n n-1 -1  is in E(L). D has the weak lower cover C = w' -n -1 n-1. By (0.2) the common lower covers of B and C are among A = w' -(n-1) -1 n and w' 1 n n-1. The step from the latter to C is a negated swap of the positive letters 1, n: not a cover (0.1). So A -> C is in E(L).
 A has the weak upper cover A' = w' -1 -(n-1) n. The common upper covers of C and A' are among C' = w' -1 -n n-1 and w' -n -(n-1) 1. The latter arises from A' by the negated swap (-1,n) -> (-n,1), i.e. the swap of 1 at position -(n-2) and n at position n over w', which contains 2: not a cover. So A' -> C' is in E(L).
 Finally A' -> C' is a negated swap at positions n-1,n; by Lemma 3 with t = t_0,...,t_{n-3} (a sign change t_0 is allowed as r is not a sign change) the first n-2 letters can be rearranged and signs changed: w' -1 can be replaced by 1 2 ... m. This gives x -> sx in E(L).

So Lemma 7 applies and L splits at m; m is unique by Lemma 8. []

Theorem B is **Conjecture 8.4 for W=B_n**, n>=3. With Theorem A the middle orders on B_n are known completely, and formula (8.1) and Table 2 of the paper hold for all n.

## 6. Computer checks

* `middle_enum.py 2 3 4`: all solutions of the rhombus conditions; 4, 8, 25 middle orders on B_2, B_3, B_4; the split positions. **The case n=3 is used in the proof.**
* `check_quotient.py 7 5`: Lemma 4, Proposition 1 and Proposition 2 for all n<=7 and all k (coordinate set for n<=6); Theorem A by enumeration for n<=5.
* `check_split.py 6`: for n=4,5,6 every edge (x,sx) of Step 2 falls under one of the treated cases; the rhombi of S1 and of the last case; Lemma 3 for n=4.
Everything agrees. These programs only test the general arguments, except for n=3.

## 7. What remains uncertain

* No Lean proof. `draft.lean` contains the statement (taken from the parallel route C, compared with the paper) and one small lemma of the argument.
* The proof of 8.4 relies on Theorem 4.13/Proposition 3.8 of the paper (published proof with one SAT check in S_5) and on the finite check n=3.
* The argument was checked by its author and by the programs above, not by a second reader. The parallel route C reports the same result with a different proof (not checked here; rank-two restrictions instead of the criterion of Lemma 7).
* Prior art: `prior.py`, GitHub and web search (2026-12-25) show only a type D result (github.com/kolinhuang0427/open-math-results, targets/schwob-2606.12129-conj8.7). Its splitting criterion is the source of the idea of Lemma 7; the proof here is written independently. Zenodo, Semantic Scholar and the Palomar registry could not be searched. One GitHub phrase search ran into a rate limit, and a tracker entry `omr/results` that names the paper could not be located or opened; what it contains is not known here.

## References
* L. Schwob, arXiv:2606.12129v2. * D. Armstrong, The sorting order on a Coxeter group, JCTA 116 (2009). * A. Bjoerner, F. Brenti, Combinatorics of Coxeter Groups, GTM 231 (Bruhat projections, Prop. 2.5.1; type B, Ch. 8).
