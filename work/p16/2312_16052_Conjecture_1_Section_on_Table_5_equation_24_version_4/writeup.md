# Conjecture 1 of arXiv:2312.16052 is a 2012 theorem of Kuba and Panholzer

**Source.** Downing, Hartung, Lucido, Williams, *Pattern Avoidance for Fibonacci Sequences using k-Regular Words*, arXiv:2312.16052v4, Conjecture 1, equation (24).

**Statement.** For r >= 1 and n >= 0,
|Av^r_n(123,121)| = |Av^r_n(132,212)| = sum_{i=0}^n 1/(n-i+1) * C(n,i) * C(n+(r-1)i-1, n-i)
(for n = 0 the last binomial is read as 1).

**Verdict: already solved, before it was posed.** We claim no priority.

## Prior art

Regular words avoiding 212 are exactly the r-Stirling permutations. Reversal and complement preserve regular words.
Complement sends {123,121} to {321,212}, and reversal sends that to {123,212}. So the two classes of the conjecture are
the r-Stirling permutations avoiding 123, respectively 132.

1. M. Kuba, A. Panholzer, *Enumeration formulae for pattern restricted Stirling permutations*, Discrete Math. 312 (2012) 3179-3194.
   They classify r-Stirling permutations avoiding patterns of length three up to Wilf equivalence for all r. The
   single-pattern classes are {312, 213} and {231, 132, 123, 321}. Hence 123 and 132 are equinumerous for every r.
2. M.-L. Bruner, *On restricted permutations on regular multisets*, arXiv:1306.4781, Table 1: for all m,
   s_{n,m}(212,123) = sum_{j=0}^n C(n,j) C(n+(m-1)j-1, n-j)/(n+1-j), cited as Theorem 9 of the 2010 preprint of [1].
   This is formula (24) with m = r.
3. D. Callan, S.-M. Ma, T. Mansour, *Restricted Stirling permutations*, arXiv:1607.06006, introduction: quotes Theorem 1 of [1]
   for r = 2, giving this same formula for both 123 and 132.

**What was read.** [2] and [3] were read in full text at the places cited. The host of the preprint of [1] was not reachable from
our machine: its class {231, 132, 123, 321} was seen only in search-engine extracts of the preprint, and its formula only
through [2] and [3]. The proof below does not depend on any of them.

**A misprint to be aware of.** Table 1 of [2] also lists s_{n,m}(212,132) as the Fuss-Catalan number C(mn+n,n)/(mn+1). For m = 2, n = 3
that is 12, but the correct count is 10 (see `check.py`). The Fuss-Catalan entry belongs to the pairs (212,213) and (212,312), as
stated in arXiv:2312.16052 itself.

## Independent proof

Let l(w) be a label, with l = 0 for the empty word. We show both classes grow by the rule
(*) a word with label l has l+1 children, with labels l+r, 1, 2, ..., l.

**{123,121}.** Build words by inserting the r copies of a new smallest letter a. If w' avoids both patterns, no larger letter lies
between two copies of a (121), so the copies form a block: w' = u a^r v. Also v is weakly decreasing (123). Conversely, if uv avoids
both patterns and v is weakly decreasing, then u a^r v avoids both: as the smallest letter, a can only play the 1 of 123 or both 1s
of 121. Let l(w) be the length of the longest weakly decreasing suffix. Then |v| = p can be any of 0,...,l. For p = 0 the new label
is l+r. For p >= 1, v starts with a letter larger than a, so the new label is p. This is (*).

**{132,212}.** Insert the r copies of a new largest letter b. By 212 they form a block, w' = A b^r B, and by 132 every letter of A is >=
every letter of B. Conversely such an insertion into an avoider AB is an avoider: b can only play the 3 of 132 or, in a block, no
part of 212. Call a cut A|B of w a site if A >= B letterwise, and let l+1 be the number of sites (both ends are sites; the empty word has one).
- Insertion at the left end: the sites of b^r w are the r cuts before the last b and the l+1 old sites, so the label is l+r.
- Insertion at the j-th site from the left, 1 <= j <= l (site 0 being the left end), so A is not empty: a cut with b to its right is a site only if nothing is to its left.
  A cut after the block is a site iff it was one in w. So the sites are the left end and the old sites j,...,l, and the label is l-j+1.
This is (*).

In both cases deleting the inserted letter recovers the parent and the block position recovers the site, so each word arises once.

**Counting.** Let a(n,l) be the number of descendants n generations below a node with label l. So a(0,l) = 1 and
a(n+1,l) = a(n,l+r) + a(n,1) + ... + a(n,l). Equivalently
a(n+1,0) = a(n,r) and a(n+1,l) - a(n+1,l-1) = a(n,l+r) - a(n,l+r-1) + a(n,l) for l >= 1. (**)

Put t = 1/(1-y), psi = 1 + y t^r, and for a power series G let L_n(G) = [y^n] G (psi^{n+1} - y psi' psi^n).
Claim: a(n,l) = L_n(t^l). We check the initial values and (**).
- L_0(t^l) = 1.
- t^l - t^{l-1} = y t^l, and L_{n+1}(yE) = [y^n] E psi (psi^{n+1} - y psi' psi^n) = L_n(E psi). With E = t^l,
  E psi = t^l + y t^{l+r} = t^l + t^{l+r} - t^{l+r-1}. This is the second relation.
- For every N >= 1, [y^N] (psi^N - y psi' psi^{N-1}) = [y^N] (psi^N - (y/N)(psi^N)') = 0. Since y t^r = psi - 1,
  L_n(t^r) = [y^{n+1}] (psi-1)(psi^{n+1} - y psi' psi^n) = L_{n+1}(1) - 0. This is the first relation.

Finally L_n(1) = [y^n] (psi^{n+1} - (y/(n+1)) (psi^{n+1})') = (1/(n+1)) [y^n] psi^{n+1}
= sum_i C(n+1,i)/(n+1) * [y^{n-i}] (1-y)^{-ri} = sum_i C(n,i)/(n-i+1) * C(n+(r-1)i-1, n-i). QED

## Verification

`check.py` compares, for (r, n <= N) = (1,6), (2,4), (3,3), (4,2), (5,2), a full brute-force list of both classes with the words
generated by the two insertions (equal as sets, no repetition), checks rule (*) at every node, and checks the recurrence
against (24) for r <= 6, n <= 12. All checks pass; for r = 2 the values are 1, 1, 3, 10, 37, 146, 602, 2563, 11181.

No Lean formalization was made, since the result is not new.
Not searched (hosts blocked or rate-limited): Zenodo, Palomar, Semantic Scholar, part of the GitHub search.
