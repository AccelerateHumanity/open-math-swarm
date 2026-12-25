# arXiv:2503.09484, Problems 4.8 and 4.6 (first question): independent confirmation (route B)

Verdict: duplicate. Route A has accepted Lean disproofs of the same statements
(`own_arXiv_2503_09484_Problem_4_8_2daac3dd`, `own_arXiv_2503_09484_Problem_4_6_60eb25af`), with the same
counterexample that this route found by its own search.

**Counterexample.** The spider S(16,12,2,1) (32 vertices, maximum degree 4) has a connected partition of
every type. So a CPET tree with maximum degree 4 can have an even number of vertices (Problem 4.8: no), and
its only vertex of degree 4 is adjacent to one leaf only (first question of Problem 4.6: no).

**Reduction used to find it.** Let v be a degree-4 vertex of a tree T with branches of orders a, b, c, d. In a
connected partition of T, the blocks not containing v each lie inside one branch, so their sizes, sorted by
branch, give a connected partition of the same type of the spider S(a,b,c,d). Hence if T is CPET, so is
S(a,b,c,d). For both questions one may therefore look at spiders. By Tom (arXiv:2409.12934, Theorem 3.2) a
CPET spider S(a,b,C,1) with a >= b >= C >= 1 has b > (C+1)^2/2.

**Search.** `sieve.cpp` tests families of types (d^q,r) and (d^x,e^y,r) on S(a,b,C,1), C >= 2, under that
inequality. The smallest survivors are S(15,12,2,1) (n=31), S(16,12,2,1) (n=32), S(21,12,2,1) (n=37),
S(30,12,2,1) (n=46). `exact.cpp` tests every partition of n on these four: 6842, 8349, 21637 and 105558
partitions, none missing. So 32 is the least even order of a CPET tree with maximum degree 4, on the strength
of this computation, of Tom's theorem and of the reduction (that minimality is not checked in Lean).

**Second check.** `verify.py` does not use the search code. It generates all connected partitions of the
spider (block of the centre, and any integer partition of each remaining leg segment) and compares the set
of types with the set of all partitions: 8349 of 8349 for S(16,12,2,1). Controls: S(6,4,1,1) has all 101
types, S(6,5,1,1) misses 2 of 135.

**Not settled here.** The second question of Problem 4.6 taken alone: is there a CPET tree with two or more
vertices of degree 4?
The Lean statement for 4.6 is the conjunction of both questions, and is refuted through the first.

Not searched: Zenodo, Palomar, Semantic Scholar (blocked); GitHub issue search was rate-limited.

References: arXiv:2503.09484; F. Tom, arXiv:2409.12934.
