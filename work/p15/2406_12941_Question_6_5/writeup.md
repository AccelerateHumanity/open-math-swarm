# Lucky cars in metered parking functions: a_k(n) is a polynomial of degree k (Question 6.5)

**Source.** S. Daugherty, P. E. Harris, I. Klein, M. McClinton, *Metered Parking Functions*, arXiv:2406.12941, Question 6.5 (published in Integers 25 (2025), A73; only the arXiv version was read).

**Verdict.** The claim is true. The proof below is complete, and is formalised in `solution.lean` (accepted by the checker, id `own_arXiv_2406_12941_Question_6_5_48afe2cd`).

## Statement

Cars 1..m arrive in order on a street with spots 1..n. When car i arrives, exactly the cars j with i-t <= j < i are still parked. It takes the first free spot p_i >= a_i, and fails if there is none. MPF_{m,n}(t) is the set of a in [n]^m for which no car fails; car i is lucky if p_i = a_i.

**Theorem.** Let t >= 1, m >= 2, 1 <= k <= m-1, and let a_k(n) be the number of a in MPF_{m,n}(t) with exactly k lucky cars. There is a polynomial P of degree k with a_k(n) = P(n) for all n >= m-1. (The same proof covers k = m.)

More precisely, there are integers w(c) >= 0, independent of n, such that for all n >= m-1

    a_k(n) = sum_c w(c) * binom(n+1-|c|, r(c)),        (*)

where c runs over the compositions with |c| = c_1+...+c_r <= m and r(c) = r <= k parts, and some c with r(c) = k has w(c) > 0.

## Proof

For a in MPF_{m,n}(t) let U = {p_1,...,p_m} be the set of spots ever used, and split U into runs (maximal intervals of consecutive integers).

**1. No interaction between runs.** All of a_i, a_i+1, ..., p_i lie in U: spots a_i,...,p_i-1 are occupied when car i arrives, and p_i is used by car i. So a_i and p_i lie in the same run, and what car i does depends only on the cars in that run.

**2. The weight depends only on run lengths.** Let w(U) be the number of preference lists on the half line with k lucky cars and set of used spots U. If V has the same sequence of run lengths, let s: U -> V be the increasing bijection; it translates each run. By step 1, a -> s∘a carries lists with used set U to lists with used set V, with outcomes p -> s∘p and the same lucky cars, and s^{-1} gives the inverse. So w(U) = w(c), with c the composition of run lengths. A list counted by w(U) belongs to MPF_{m,n}(t) exactly when U is contained in [n]. Hence a_k(n) is the sum of w(U) over U contained in [n].

**3. Counting positions.** The number of U in [n] with run lengths c, L = |c| and r parts, is binom(n+1-L, r) whenever n+1-L >= 0: append an empty spot n+1; there are n+1-L empty spots, each preceded by a possibly empty run, and one chooses which r of these runs are nonempty.

**4. Range of n.** If w(c) != 0 then L <= m, as m cars use at most m spots. So for n >= m-1 all the numbers n+1-L are >= 0, and (*) holds. For fixed r, binom(x, r) at integers x >= 0 is given by a polynomial in x of degree r. Hence a_k(n) agrees with a polynomial for all n >= m-1.

**5. Degree at most k.** Let u be the left end of a run, and car i a car parking at u. If it were unlucky, spot u-1 would be occupied on its arrival, so u-1 would be in U, a contradiction. So each run contains a lucky car, and r <= k.

**6. Degree exactly k.** The coefficient of n^k is (1/k!) times the sum of w(c) over c with k parts, and all w(c) >= 0. It is positive: let car i <= k prefer spot (m+1)(i-1)+1, and let each later car prefer the spot where the previous car parked. That spot is occupied since t >= 1, and the next spot is free, so cars k+1,...,m are unlucky and extend the last run. Exactly k cars are lucky and there are k runs. QED

The bound n >= m-1 is exactly the condition n+1-L >= 0 for L = m.

## Lean formalisation

`Statement` in `solution.lean` is the theorem above. Spots are `Fin n` and cars `Fin m`. `Parks t a p` says that every car i parks and does so in spot p i; `Parks.unique` shows that the outcome is unique. The formal proof replaces step 3 by an induction on the number of runs, removing the last run, which gives a_k(n) = sum_{j<=k} c_j binom(n+1-m, j) with natural numbers c_j and c_k != 0.

## Numerical check

`check.py` enumerates all preference lists, reads the weights w(c) off at n = 2m-1, and compares (*) with direct counts: m = 2, 3, 4 with m-1 <= n <= 9, and m = 5 with 4 <= n <= 7, for all 1 <= t <= m+1 and 1 <= k <= m. It also checks r <= k and that a pattern with r = k occurs. No discrepancy was found.

## Prior art and what remains uncertain

- Web searches found no answer to the question. In the public repositories we could read, facebookresearch/atlas-lean formalises results of this paper (including the all-lucky count, Proposition 6.4), but we found no statement there about Question 6.5.
- GitHub issue search was rate-limited and only partly completed. Zenodo, the Palomar registry and Semantic Scholar (citation index) could not be opened. An earlier answer there cannot be excluded.

## References

- S. Daugherty, P. E. Harris, I. Klein, M. McClinton, *Metered Parking Functions*, arXiv:2406.12941; Integers 25 (2025), A73.
