# The Möbius function of D_S(λ) is not bounded by 1: a counterexample to Conjecture 2.42

Source: A. Khoroshkin, I. Makedonskyi, *Bubble sort and Howe duality for staircase matrices*,
arXiv:2502.21184v5, Conjecture 2.42.

**Verdict: the conjecture is false.** There is an interval with μ = −2 already for #S = 9, and μ is
unbounded even when S is a disjoint union of five chains. Conversely the conjecture is true
when S is a disjoint union of at most four chains (computer-assisted, a finite closure with 22 vectors).

## Statement

S is a finite poset with an injective order-reversing v: S → {1<…<m} such that v(s)<v(t)<v(r) and s≻r imply
t≻r (Definition 2.1). D_S(λ) is the set of compositions d ∈ Z_{≥0}^m whose nonzero entries are the parts of
λ, with d_l = 0 for l ∉ v(S) and d_{v(s)} ≥ d_{v(t)} whenever s≻t. It has the order induced from the Bruhat order
of S_mλ, with the decreasing rearrangement as minimum: x ≤ y iff every decreasingly sorted prefix of x
is entrywise ≥ that of y. (Definition 1.15 as printed literally describes the weak order; formula (1.18), the reference to
[BB, Th. 2.1.5] and the examples show that the strong Bruhat order is meant.)

**Conjecture 2.42.** The Möbius function of D_S(λ) takes values in {−1,0,1}.

## Counterexample 1 (#S = 9)

S = {s_1,…,s_9}, v(s_i)=i, with the only relations s_2≻s_3, s_4≻s_5, s_7≻s_8 (chains of sizes 1,2,2,1,2,1),
λ = (6,5,5,4,3,3,2,2,1), and

    a = 5 | 6 3 | 3 2 | 4 | 5 1 | 2        b = 3 | 5 2 | 4 1 | 3 | 6 2 | 5

Then **μ(a,b) = −2**. The interval [a,b] has 443 elements. This pair was found by the agent on route B of this
project (which started from its own example with 12 elements); it was re-checked here with an independent
program (`check_formula.py`, `verify.py`), directly from the definition, and by the following hand computation.

## Counterexample 2 (#S = 12, five chains)

S = disjoint union of consecutive chains of sizes 2,3,2,3,2, λ = (6,5,5,4,3,3,3,3,2,1,1) (and one zero),

    a = 5 3 | 6 3 1 | 4 2 | 5 3 0 | 3 1        b = 3 1 | 5 3 0 | 4 2 | 6 3 1 | 5 3

Then **μ(a,b) = 2**; the interval has 3122 elements. `python3 verify.py` recomputes this from the definition.
It was found by the transfer method below, which searches all multiplicities at once and shows that, for
five chains, no example has fewer than 12 elements.

## A formula for μ, and the hand check of Counterexample 1

Let S be a disjoint union of R chains occupying consecutive blocks ("rows" 1,…,R), N = #S, v bijective.
Let P be the poset for distinct parts, i.e. the permutations x of the N ranks (rank 1 = largest value) that
increase in rank inside every row, and let Q = D_S(λ).

*Step 1.* Replacing ranks by values is a monotone map π: P → Q, and ψ(q) = least element of π^{-1}(q) is
monotone with ψπ ≤ id (Lemma 2.9 of the paper). Write c = ψπ and b\* = ψ(b). For a ∈ Q,

    μ_Q(a,b) = Σ_{x ∈ π^{-1}(a)} μ_P(x,b*).

Indeed, let g(a) be the right side. For each a, Σ_{a'≥a} g(a') = Σ_{x: c(x) ≥ ψ(a)} μ_P(x,b\*) =
Σ_{x ≥ ψ(a)} μ_P(x,b\*), which is 1 if a=b and 0 otherwise.

*Step 2.* P is a parabolic quotient of S_N, so by Deodhar's theorem (also Corollary 2.34 of the paper)
μ_P(x,b\*) = (−1)^{ℓ(x)−ℓ(b\*)} if x ≤ b\* and the interval [x,b\*] of S_N lies in P, and 0 otherwise. By the lifting
property [x,b\*] ⊂ P iff s_k x ≰ b\* for each pair k,k+1 of neighbouring positions in one row.

*Step 3.* Encode x by the word w_x ∈ {1,…,R}^N, whose q-th letter is the row containing the q-th
largest rank. For the word w_b of b\*, letters belonging to equal values are sorted increasingly. Put
D_i(q) = #{letters ≤ i among the first q letters of w_x} − the same for w_b, D_0 = D_R = 0. Then:

* x ≤ b\* implies D_i(q) ≥ 0 for all i,q. Suppose k, k+1 are the positions of the j-th and (j+1)-st entry
  of row i, and let the j-th and (j+1)-st letters i in w_x be at places p<p'. Let D^k(q) be the analogous difference for
  positions ≤ k. Then s_k x ≤ b\* iff D^k(q) ≥ 1 for all q ∈ [p,p'), because the exchange lowers D^k
  by one exactly there. For such q the first q letters of w_x contain j letters i; if those of w_b contain
  B letters i, then D^k(q) = D_{i−1}(q) + j − min(B,j) and D_i(q) = D_{i−1}(q) + j − B. If D^k(q)=0
  then D_{i−1}(q)=0 and B ≥ j, so D_i(q) ≤ 0, so D_i(q)=0. Conversely D_{i−1}(q)=D_i(q)=0 gives B=j, D^k(q)=0.
* Conversely, if D_i(q) ≥ 0 for all i,q and the condition (∗) below holds, then x ≤ b\*: for k inside row i put
  j' = number of entries of row i up to k, and A, B the numbers of letters i in the first q letters of w_x, w_b;
  D^k(q) = D_{i−1}(q) + min(A,j') − min(B,j') lies between the values for j' = 0 and j' large or is
  larger (min(A,j')−min(B,j') is monotone in j' from 0 to A−B), so it is ≥ min(D_{i−1}(q), D_i(q)) ≥ 0.

So, up to a global sign, **μ(a,b) = ± Σ_w (−1)^{inv(w)}**, over the words w obtained from a by ordering, for each value, the
rows containing it, such that all D_i(q) ≥ 0 and

(∗) between any two consecutive occurrences of a letter i in w there is a q (after the first of them, before the
second) with D_{i−1}(q) = D_i(q) = 0.

*Counterexample 1.* w_b = 5 2 6 3 1 4 2 5 3, and the words w for a are 2·{1,5}·4·{2,3}·{3,6}·5, each pair in one of
two orders: eight words. All have D ≥ 0. The letters occurring twice are 2, 3 and 5. One finds:

* D(2) = 0 if the first pair is ordered 5 1; if it is 1 5 there is no zero of the needed kind near there;
* D_1(5)=D_2(5)=D_3(5)=0 if the second pair is ordered 3 2, not if 2 3;
* D(7) = 0 if the third pair is ordered 6 3, not if 3 6.

Letter 2 occurs at place 1 and at place 5 or 6, letter 3 at place 5 or 6 and place 7 or 8, and
letter 5 at place 2 or 3 and place 9. Call the three choices 51, 32, 63 "good". Then (∗) for letter 2 says "first
or second is good"; for letter 3 "second or third is good"; for letter 5 "first or third is good"
(at q=5 one has D_4 = D_5 = 1, so the second pair does not help letter 5). So at least two of the three choices are good:
three words with exactly two, and one with all three, of opposite signs. The sum is ±(3 − 1) = ±2. ∎

The recursion gives the sign, μ = −2.

## μ is unbounded

**Proposition.** For each k there are S, a disjoint union of five chains, and λ with an interval on which μ = 2^k.

*Proof.* Let (a,b) be Counterexample 2, and let S have five consecutive chains of lengths 2k,3k,2k,3k,2k. For
t=1,…,k let a^{(t)}, b^{(t)} be a, b with 7(k−t) added to every entry. In row i put row i of a^{(1)}, then row i of a^{(2)}, …,
and define the same for b. Call the results A and B; they lie in one D_S(Λ). For the thresholds c separating the
copies, A and B have the same number of entries ≥ c in every row, and in each row these are its first entries.
So the sets {n : A_n ≥ c} and {n : B_n ≥ c} coincide. If A ≤ X ≤ B, then the counts #{l ≤ n : X_l ≥ c} are squeezed between those of B and A,
so {n : X_n ≥ c} is the same set. So X consists of k independent pieces, and the count comparisons for
thresholds inside the t-th copy are exactly those of the t-th piece (the positions between carry a constant).
Hence [A,B] ≅ [a,b]^k and μ(A,B)=2^k. ∎

With Counterexample 1 in place of 2, the same argument gives (−2)^k with six chains and #S = 9k.

## What remains true

**Theorem (computer-assisted).** If S is a disjoint union of at most four chains and λ is arbitrary, or if S is a
disjoint union of chains and λ, padded by zeros to length #S, has at most four distinct values, then μ takes values in {−1,0,1}.

*Proof.* The second case follows from the first: D_S(λ) is the set of non-negative integer matrices with
prescribed row sums (chain lengths) and column sums (multiplicities), ordered by comparing all corner sums, and transposing the
matrix is an isomorphism. For the first case read the formula above letter by letter. The state is the vector
D and the set of blocked letters: i is blocked after a use, until D_{i−1}=D_i=0. With e_i=D_i−D_{i−1}:
since the last q with D_{i−1}=D_i=0, the word w has used i at most once, so e_i ≤ 1, and e_i = 1 implies that i is blocked; a state with
e_i ≤ −2, or e_i=−1 and i blocked, contributes nothing, because D_{i-1}=D_i=0 can be reached again only through a (first or second) use of i that is
forbidden. So there are finitely many states. Up to a factor depending only on the contents, the sign is a product of local
signs (−1)^{D_x(before)+D_{y−1}(after)}, for a step in which w uses x and w_b uses y. This is seen by summing by parts the number of
later-row letters already used in the column. Reading y gives an operator T_y on signed combinations of states. A column
of b is a product T_R^{b_R}…T_1^{b_1}, followed by the projection to one value of D. `closure.py` computes
the closure of the start vector under all these operations, without any bound on the
exponents b_i, since repeated vectors are recognized. For R = 2, 3, 4 it is finite, with 2, 6 and 22 vectors (up to sign), and the
only vectors at D=0 are ± the start vector, so every μ is 0 or ±1. ∎

For R = 5 the coefficients grow without bound, in agreement with the Proposition.

## Verification code

* `verify.py`: Counterexample 2 by the defining recursion (3122 elements, μ=2). No other input.
* `check_formula.py`: both counterexamples by recursion and by the formula, and 7550 random pairs with
  2 to 6 chains, #S ≤ 9 (2976 with μ≠0): |μ| agrees in all.
* `closure.py R n`: the closure; `short.py 5 14`: the layered search showing that with five chains |μ| ≥ 2 first occurs at #S = 12.
* `grid.cpp`, `forest.cpp`, `transfer.py`: earlier searches (random tables and forests), which found nothing.

## Remaining uncertainty

An earlier exhaustive computation of this project (all S with #S ≤ 8, all λ) found only −1, 0, 1. Together with
Counterexample 1 it would make 9 the minimum for surjective v; that computation was not repeated here.
Prior art: the GitHub and tracker lookup and two web searches found nothing on this conjecture beyond the paper.
Zenodo, the Palomar registry and Semantic Scholar could not be opened, and one GitHub query was rate-limited.

## References

* A. Khoroshkin, I. Makedonskyi, arXiv:2502.21184v5.
* V. Deodhar, Some characterizations of Bruhat ordering on a Coxeter group and determination of the relative Möbius function, Invent. Math. 39 (1977).
* J. Stembridge, A short derivation of the Möbius function for the Bruhat order, J. Algebraic Combin. 25 (2007).
