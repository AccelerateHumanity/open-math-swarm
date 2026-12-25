# Wikipedia/GeodeticGraph.lean: no progress

Targets, both open:
- `strongly_regular_geodetic_infinite`: the set of n for which some G on Fin n has G != top and `G.IsSRGWith n k l 1` for some k, l is infinite.
- `strongly_regular_geodetic_not_moore`: some such G is not `CliqueFree 3`.

Formal statement is faithful: G != top on Fin n forces a non-adjacent pair, mu=1 forces connected diameter 2, l and k are uniquely determined, and having a triangle is the same as l>0; no edge case (n=0, disconnected, complete) helps. No earlier resolution in the sources that could be reached. 

## Parameter analysis (elementary; not claimed as new)
Neighbourhoods are disjoint unions of K_{l+1}, so (l+1) | k and maximal cliques have l+2 vertices; v = 1+k(k-l).
Eigenvalues other than k are the roots of x^2-(l-1)x-(k-1). Put a=l-1, d^2=a^2+4(k-1).
Unless the multiplicities are equal (then 2k+(v-1)a=0, so l=0, k=2, the pentagon), d is an integer
dividing 2k+(v-1)a. Modulo d, 4k = 4-a^2, and so
16(2k+a k(k-l)) = (4-a^2)(8-4a^2-a^3) = (a+2)^2 (a-2)(a^2+2a-4) mod d.
Elementary parameter analysis: with a=l-1 and d^2=a^2+4(k-1), integrality of multiplicities forces d | (a+2)^2(a-2)(a^2+2a-4), nonzero for integers a>=-1 except a=2, so for each l != 3 only finitely many parameter sets survive (plus the pentagon conference case at l=0). For l=3 the sets (m^4-3m^2+1, m^2, 3, 1), m even, m>=8, m = 0,2,3 mod 5, pass integrality, clique-divisibility and k>=(l+1)(l+2), so these conditions cannot refute infinitude. Finiteness for l != 3 is already stated in the public PR Okidoki9903/unsolved-science#1739 (its description was read, its Lean proof was not checked), so it is not claimed as progress. 

The bound k>=(l+1)(l+2) for l>0 is quoted from memory (Bose-Dowling / Brouwer-Neumaier), not checked in a source.
Script: `scratch/Wikipedia_GeodeticGraph/feas.py` (l<=40, k<40000) lists the parameter sets passing these
tests and asserts the divisibility on each one. It gives (10,3,0,1), (50,7,0,1), (3250,57,0,1) for l=0,
none for l=1, only (400,21,2,1) for l=2, and 58 sets for l=3 starting at (3905,64,3,1).

## Sources
- Blokhuis, Brouwer, Geodetic graphs of diameter two, Geom. Dedicata 25 (1988) 527-533 (cited in the Lean file; not opened)
- Deutsch, Fisher, On strongly regular graphs with mu=1, European J. Combin. 22 (2001) 303-306 (cited in the Lean file; not opened)
- https://github.com/Okidoki9903/unsolved-science/pull/1739 (description read)
- https://github.com/lefttosolve2/open-math-agents/pull/192405 (most of the single Lean file read; an unproved reduction to a fibre structure for (400,21,2,1), not a resolution)
- https://en.wikipedia.org/wiki/Geodetic_graph (search extract only)

Not opened: Brouwer's SRG table, the papers BB88 and DF01, Zenodo, Palomar (hosts blocked); 1337isnot1337/solved-conjectures#1636 and #1664 (Weetman's finiteness conjecture, seen only as titles). GitHub search was rate limited for part of the run.
