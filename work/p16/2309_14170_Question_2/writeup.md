# T_n has an involution matching (arXiv:2309.14170, Question 2)

**Source.** Peter M. Higgins, *Finite regular semigroups with permutations that map elements to inverses*, arXiv:2309.14170, Question 2: "Does T_n have an involution matching?"

**Statement.** T_n is the semigroup of all maps {1..n} -> {1..n} under composition; b is an inverse of a if aba=a and bab=b. For every n there is a map phi: T_n -> T_n with phi(phi(a))=a and phi(a) an inverse of a, for every a.

**Verdict.** True (claimed proof). The statement and the whole proof for T_n are formalized in `solution.lean`, accepted by the project's checker as `own_arXiv_2309_14170_Question_2_3ee522ec` (axioms: propext, Classical.choice, Quot.sound). Theorem 2 below, for disconnected relations, is proved here on paper only; T_n does not need it.

## 1. A theorem on biregular relations

Let R, C be finite sets and E a relation between them in which every i in R has exactly d neighbours N(i), every j in C has exactly e neighbours N(j), with d,e >= 1. On V = R x C put (i,j) ~ (i',j') when i E j' and i' E j. This relation is symmetric, every vertex has exactly de neighbours (counting itself if it is a loop), and (i,j) is a loop iff i E j.

**Theorem 1.** If the bipartite graph E is connected, there is an involution f of V with v ~ f(v) for all v.

**Lemma (cut bound).** Let E be connected and let S be a nonempty subset of V containing no loop. Then the number s of ordered pairs (v,w) with v in S, w not in S, v ~ w is at least de.

*Proof.* Write S_i = {j : (i,j) in S}, S^j = {i : (i,j) in S} and M(i,i') = |S_i ∩ N(i')|, so 0 <= M <= d. As S has no loop, S_i ∩ N(i) is empty and M(i,i)=0. Counting by the first coordinates,

  s = sum over (i,i') of |S_i ∩ N(i')| · |N(i) \ S_i'| = sum over (i,i') of M(i,i')(d - M(i',i)).

The diagonal contributes 0. An unordered pair {i,i'} with a=M(i,i'), b=M(i',i) contributes a(d-b)+b(d-a). This is 0 if (a,b) is (0,0) or (d,d). Otherwise call the pair *unbalanced*; it then contributes at least d. (If 0<a<d, the expression is linear in b and equals ad >= d at b=0 and d(d-a) >= d at b=d. If a=0 it is bd with b>0. If a=d it is d(d-b) with b<d.) Hence s >= d·(number of unbalanced row pairs). By the symmetry between rows and columns also s >= e·(number of unbalanced column pairs).

Suppose s < de. Then there are fewer than e unbalanced row pairs and fewer than d unbalanced column pairs.

(1) *If (i,j) in S, some i' in N(j) has N(i') ⊆ S_i; dually some j' in N(i) has N(j') ⊆ S^j.* Each of the e rows i' in N(j) has M(i,i')>0, because j lies in S_i ∩ N(i'). Fewer than e of these pairs are unbalanced, so for some i' we have M(i,i')=d, i.e. N(i') ⊆ S_i. The dual statement is the same argument for columns.

(2) *Every active row i (S_i nonempty) is in an unbalanced pair.* Otherwise let P = {i' : N(i') ⊆ S_i}. It is nonempty by (1). If a in P, j in N(a) and i' in N(j), then j in S_i, so M(i,i')>0, and since {i,i'} is balanced, i' in P. So P is closed under passing to rows with a common neighbour, and by connectedness P=R. Then i in P, so M(i,i)=d>0, a contradiction.

(3) *There are at least 2e active rows.* Fix (i0,c) in S. By the dual of (1), |S^c| >= e. Let k in N(c). For each l in S^c we have M(l,k)>0. If S_k were empty, all M(k,l) would be 0, so k would be in at least e unbalanced pairs, which is impossible. So k is active. The sets S^c and N(c) consist of active rows, are disjoint since S has no loop, and have sizes >= e and = e.

By (2) and (3) there are at least 2e/2 = e unbalanced row pairs, a contradiction. ∎

*Proof of Theorem 1.* Let L be the set of loops. Take two disjoint copies of the graph on V and join all pairs of distinct vertices that are both loops, in either copy; call this simple graph D. It has 2|V| vertices, an even number. Suppose D has no perfect matching. By Tutte's theorem there is a vertex set U such that D-U has more than |U| odd components; by parity it has at least |U|+2. At most one component contains loops, since any two remaining loops are adjacent. So at least |U|+1 components contain no loop. For such a component X choose a copy that it meets, and let S be the part of X in that copy. S is nonempty and loopless, and every edge of the original graph from S to its complement ends (in that copy) in U. By the Lemma X sends at least de edges to U. But each vertex of U receives at most de edges of the original graph, so (|U|+1)de <= |U|de, a contradiction. Take a perfect matching of D and define f(v)=w if the first copy of v is matched to the first copy of w and v ~ w, and f(v)=v otherwise. In the second case v is a loop, so v ~ f(v) always. ∎

**Theorem 2 (not formalized).** Theorem 1 holds without connectedness. *Proof.* Let the components of E be on R_k ∪ C_k; each is biregular with the same d,e. On R_k x C_k use Theorem 1. For k ≠ l every neighbour of a vertex of R_k x C_l is in R_l x C_k and conversely, so this part of the graph is bipartite and regular of degree de >= 1 and has a perfect matching. ∎

Consequence: a 0-rectangular band whose nonzero D-class has the same number of idempotents in each row and the same number in each column has an involution matching. Questions 3 and 4 of the paper in general are not settled by this.

## 2. Application to T_n

A map a has a kernel partition ker a and an image im a, with |im a| equal to the number of classes of ker a. Fix a partition K0, let R be the set of partitions of the same type (block sizes) as K0, C the set of subsets of size equal to the number of blocks, and K E I mean that I is a transversal of K.

*Biregular.* S_n acts on R and on C preserving E, and is transitive on each. d,e >= 1 because every partition has a transversal.

*Connected.* Let K in R, let t=(x y) be a transposition with x,y in different blocks A, B of K. A set consisting of x, y and one point from each other block is a transversal both of K and of tK, whose blocks are A-x+y, B-y+x and the others. So K and tK have a common neighbour (if x,y are in one block, tK=K). Transpositions generate S_n and every column has a neighbour, so E is connected.

By Theorem 1 we get an involution f on R x C for each type; together they give an involution f on all pairs (ker a, im a). Write f(ker a, im a)=(K',I'). Then I' is a transversal of ker a and im a is a transversal of K'.

*Lifting to maps.* There is exactly one inverse b of a with ker b=K' and im b=I'. Existence: let z(x) be the point of im a in the K'-block of x, and let b(x) be the point y of I' with a(y)=z(x). Then ab=z, z fixes im a, so aba=a; and b(z(x))=b(x), so bab=b; the kernel and image are as required. Uniqueness: let b, b' be two such inverses. From b'(ab'x)=b'x and equal kernels, b(ab'x)=b(x); applying a gives a b' x = a b x. As b'x lies in im b, say b'x=bv, applying b gives bx = b a b x = b a b' x = b a b v = bv = b'x.

Put phi(a)=b. Then phi(b) is the inverse of b with kernel ker a and image im a, and a is such an inverse; by uniqueness phi(phi(a))=a. ∎

## 3. Checks

`check_cut.py` computes, for random connected biregular graphs with up to 9+9 vertices, the maximum flow from non-loop vertices to the set of loops (the minimum of s over loopless S containing the vertex). It was at least de, and in fact equal to de, in all 813 cases. It also finds the matchings by computer for all kernel types with n <= 6 except (3,2,1), which was skipped for size.

Lean: `solution.lean` contains `match_of_cut` (Tutte step), `cut_bound` (Lemma), `biregular_involution` (Theorem 1), `type_involution` and `solution`.

## 4. Prior art and what remains uncertain

The question is stated as open in the source (published in Semigroup Forum, 2024). Higgins's arXiv:2610.01912 concerns Question 1; a text search of it found no treatment of T_n. Web searches found no solution. An open GitHub issue, the-omega-institute/trureturing #20482, is titled as a preregistration of Question 3; its body could not be read, and no file name in that repository suggests a solution (file contents were not searched). GitHub search was rate-limited in part, and Zenodo, the Palomar registry, Semantic Scholar and MathOverflow question 325477 (the related "colour alignment problem") could not be opened, so an earlier solution there cannot be excluded.

## References

1. P. M. Higgins, arXiv:2309.14170.
2. P. M. Higgins, *Permutations of a semigroup that map to inverses*, Semigroup Forum 89 (2014) 169-182 (permutation matching of T_n; cited through [1]).
3. P. M. Higgins, *Involution matchings, ...*, Semigroup Forum 98 (2019) 669-689, arXiv:1811.04472 (cited through [1]).
4. P. M. Higgins, arXiv:2610.01912.
5. W. T. Tutte, *The factorization of linear graphs*, J. London Math. Soc. 22 (1947) 107-111; Mathlib `SimpleGraph.tutte`.
