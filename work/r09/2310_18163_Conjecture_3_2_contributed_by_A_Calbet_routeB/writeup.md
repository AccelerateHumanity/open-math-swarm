# Calbet's two-families conjecture (Conjecture 3.2 of arXiv:2310.18163): partial results

**Verdict: partial.** The conjecture is not settled here. No Lean proof.

## Statement

Let b >= a >= 2 and let (A_i,B_i), i in I, be finitely many pairs of finite sets with

1. |A_i| = a, |B_i| = b, |A_i ∩ B_i| = 2;
2. A_i ∩ B_j is not a subset of A_k ∩ B_k for all i, j, k in I with i != j.

Conjecture: |I| <= f(a,b) := sum_{i=2}^{a} 2^(i-2) C(a+b-2i, a-i).

Known from the source: f(a,b) is attained; the bound holds if all sets lie in a set of size a+b-2 (proof not given
there); |I| <= C(a+b-2, a-2) in general, by Bollobás's theorem.

Notation: n = a+b-2, X = union of all sets, C_i = A_i ∩ B_i, D_i = A_i \ C_i, S_i = A_i ∪ B_i (so |S_i| = n),
and G is the graph on X with edge set {C_i}. The *skew* version requires condition 2 only for i < j in some
total order of I. For s >= 0 put

  f_s(a,b) = sum_{i=2}^{min(a,s+1)} 2^(i-2) C(a+b-2i, a-i)   (for 2s <= n), so f_s <= f, and f_s = f for s >= a-1.

## Theorem 1 (rank criterion; valid in the skew version, any a, b >= 2)

Let K be an infinite field of characteristic 2, and M an alternating X × X matrix over K (symmetric, zero
diagonal) with M_xy = 0 whenever xy is not an edge of G. Let 2s = rank M. Let I_M be the set of those i for which
M at C_i is nonzero and the rows of M indexed by S_i have rank 2s. Then |I_M| <= f_s(a,b).

**Proof.** If I_M is empty there is nothing to prove; otherwise 2s <= |S_i| = n. Factor M: there are a
2s-dimensional space V_1 with a nondegenerate alternating form b_1, and vectors u_x spanning V_1, with
M_xy = b_1(u_x,u_y). For i in I_M the rank condition says that {u_x : x in S_i} spans V_1. Let V = V_1 ⊕ K^(n-2s),
let β be b_1 extended by zero, and v_x = (u_x, r_x). Then β(v_x,v_y) = M_xy for every choice of the r_x. For a given i
in I_M, det(v_x : x in S_i) is a nonzero polynomial in the coordinates of the r_x: take r_x = 0 on 2s elements of S_i whose u_x
form a basis of V_1 and let the other n-2s vectors r_x be the standard basis. K is infinite, so
the r_x can be chosen with {v_x : x in S_i} a basis of V for all i in I_M at once.

Define D : Λ^a V -> Λ^(a-2) V by D(w_1∧...∧w_a) = sum_{p<q} β(w_p,w_q) (product of the other w's).
Signs are irrelevant in characteristic 2. This is well defined: it is multilinear, and if w_p = w_q = w then the term
omitting both is β(w,w) = 0 times something, the terms omitting p and r and omitting q and r cancel, and all other terms
contain w twice.

Write [A] for the wedge of the v_x, x in A, and P_ij = D([A_i]) ∧ [B_j] in Λ^n V = K. Then

  P_ij = sum over {x,y} ⊂ A_i of M_xy [A_i \ {x,y}] ∧ [B_j].

A nonzero term needs xy to be an edge of G and A_i \ {x,y} to be disjoint from B_j, that is A_i ∩ B_j ⊂ {x,y}, an edge C_k.
For i < j this contradicts condition 2. For i = j it forces {x,y} = C_i, so P_ii = M_{C_i} det(S_i), which is nonzero.
So P is triangular with nonzero diagonal on I_M, and |I_M| <= rank D.

*Rank of D.* Let R_s(n,a) be the rank of D : Λ^a K^n -> Λ^(a-2) K^n for a form of rank 2s; R_0 = 0. For s >= 1 take a
hyperbolic pair e_1,e_2, its complement V' and D' on ΛV'. For z in ΛV': D(e_1 z) = e_1 D'z, D(e_2 z) = e_2 D'z,
D(e_1e_2 z) = z + e_1e_2 D'z, D(z) = D'z. The first two parts contribute 2 R_(s-1)(n-2,a-1). In the remaining part
D'^2 = 0 in characteristic 2 (each pair of disjoint pairs is removed in two orders), so D'w = D(e_1e_2 D'w) lies
in the image {z + e_1e_2 D'z}, whose dimension is dim Λ^(a-2)V' = C(n-2,a-2). Hence

  R_s(n,a) = C(n-2,a-2) + 2 R_(s-1)(n-2,a-1),

which gives R_s(n,a) = sum_{i=2}^{s+1} 2^(i-2) C(n-2(i-1), a-i) = f_s(a,b), as n-2(i-1) = a+b-2i. ∎

The bound is sharp for 1 <= s <= a-1, b >= a: take the classes I_2,...,I_(s+1) of Calbet's example; there G is s disjoint edges.

## Corollaries

**1.** If every A_i ∪ B_i contains all vertices of G, then |I| <= f_s(a,b) with s = floor(|V(G)|/2), so the
conjecture holds. The ground set may be arbitrarily large. This contains Calbet's case |X| = a+b-2, also in the skew version.
(Take M with all edges of G nonzero; all nonzero rows are indexed by V(G) ⊂ S_i; f_s increases with s.)

**2.** Let H be a complete multipartite subgraph of G (at least 2 parts, all cross pairs are edges of G; not
necessarily induced). Then |{i : C_i in H}| <= C(a+b-4, a-2). (Give the parts pairwise non-parallel vectors
of K^2, put M_xy = det(u_x,u_y) on V(H) and 0 elsewhere. The rank is 2, and S_i contains the edge C_i, whose rows have rank 2.)
In particular:
 - for every point x, at most C(a+b-4, a-2) indices i have x in C_i;
 - if G is complete multipartite apart from isolated points, then |I| <= C(a+b-4,a-2). This covers every system in which the C_i
   pairwise intersect (G is then a star or a triangle);
 - |I| <= t C(a+b-4,a-2) if G is covered by t complete multipartite subgraphs, for instance if G has a vertex cover of size t.

**3.** If a = b >= 3 and G is covered by two complete multipartite subgraphs, the conjecture holds.
Indeed f(a,a) >= 2 C(2a-4,a-2). With m = a-2 the ratio f/C(2m,m) is the sum over k = 0..m of
r_k = 2^k C(2m-2k,m-k)/C(2m,m). Since C(2j-2,j-1)/C(2j,j) = j/(2(2j-1)) >= 1/4, r_k >= 2^(-k), and r_1 = 1/2 + 1/(4m-2).
So the ratio is at least 2 - 2^(-m) + 1/(4m-2), which is >= 2 when 2^m >= 4m-2 (m = 1 and m >= 4);
for m = 2, 3 the ratios are 14/6 and 48/20.

**4 (a = 4, and one less than Bollobás).** For b >= a >= 4, |I| <= C(a+b-2,a-2) - 1; for a = 4 this is the conjecture.
Proof: the pairs (D_i,B_i) satisfy Bollobás's theorem. If |I| = C(n,a-2), uniqueness in that theorem (quoted in the source) says that
they are all the partitions of one n-set, so X is that n-set (C_i ⊂ B_i) and Corollary 1 gives |I| <= f(a,b).
But f(a,b) < C(n,a-2): in Calbet's example i -> D_i is injective into the (a-2)-subsets of [n], and no D_i contains {1,2}.
Finally f(4,b) = C(b,2) + 2(b-2) + 4 = C(b+2,2) - 1. ∎

## The skew version is false on larger ground sets

For a = b = 4, f = 14. The following ordered system has 15 members on 7 points and satisfies condition 2 for all i < j and all k
(A: in A only, B: in B only, C: in both, dot: in neither). The edges C_i are 01, 23, 45.

    A.BACCB  BA.ACCB  .AABCCB  A.CCABB  CCABAB.
    BACCAB.  CCBAAB.  CCBBA.A  BBAACC.  BACCB.A
    AACCB.B  ABCCBA.  AB.BCCA  CCBAB.A  CC.BBAA

So 15 = C(6,2), the full Bollobás bound, is attained. Consequence: an argument whose only output is a triangular
matrix with nonzero diagonal, like Theorem 1, proves the skew version too and therefore cannot prove the full conjecture. A proof
must use condition 2 in both directions. This is where the method above stops: when G has large alternating rank and some
S_i misses vertices of G, the form cannot be made to live on an n-dimensional space.

## Computations (evidence only)

- `check.py` verifies the 15-member system, the rank formula over GF(2) for all n <= 10, and that f(a,b) equals the alternating sum
  C(n,a-2) - C(n,a-4) + C(n,a-6) - ... for the tested a <= b.
- `search.cpp` (local search for a given G; not exhaustive) never exceeded the conjectured value: 14 for (4,4) on 6 to 8 points,
  48 for (5,5) on 8 to 11 points, 75 for (5,6) on 10 points, with matchings for G and, for (4,4) and for (5,5) on 8 to 10 points, also
  random graphs G. For G a triangle, a star, K_4 or K_{2,2} it found exactly C(a+b-4,a-2) for (5,5) and (4,5).
- `lym.py` (exact, CP-SAT): on ground sets of 4 and 5 points, systems with variable sizes satisfy sum 1/f(|A_i|,|B_i|) <= 1
  (f with min(a,b) as upper limit). Whether this LYM-type inequality holds in general is open here.

## What remains open

The conjecture for a >= 5 when G is not covered by the corollaries. The first case is a = b = 5 (known now: |I| <= 55, conjectured 48).

## Independent overlap and sources not checked

Another agent of this project (route C) independently noted the characteristic-2 argument for ground sets of size a+b-2.
Calbet had proved that case already; his proof is not in the source, so we do not know whether it is the same.
Zenodo, Semantic Scholar and the Palomar registry could not be opened, and most GitHub searches were refused by rate limits, so novelty is not certain.

## References

- A. Calbet, Conjecture 3.2 in: A collection of open problems in celebration of Imre Leader's 60th birthday, arXiv:2310.18163.
- Problems from BCC30, arXiv:2409.07216.
- A. Calbet, K_r-saturated graphs and the Two Families Theorem, arXiv:2302.13389.
- B. Bollobás, On generalized graphs, Acta Math. Acad. Sci. Hungar. 16 (1965) 447-452.
