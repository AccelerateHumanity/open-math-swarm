# Alternating Hamilton paths between any two vertices of a balanced 2-coloured K_{2n+1}

**Source.** P. Gregor, H. P. Hoang, A. Merino, O. Mička, *Generating all invertible matrices by row
operations*, arXiv:2405.01863, Section 8, open question (7): "Is it true that the complete graph
K_{2n+1} with 2-colored edges so that every vertex is incident with exactly n edges of each color
contains an alternating Hamilton path between any two vertices?" (Alternating: consecutive edges
differ in colour. The colour of the first edge is not prescribed.)

**Verdict.** Yes. Theorem: *for every such colouring and any two distinct vertices x, y there is an
alternating Hamilton path with ends x and y.* A complete proof follows; it is checked in Lean 4
(`solution.lean`, checker id `own_arXiv_2405_01863_Section_8_open_questi_5dc9051f`).

**Status of the literature.** See the end: some older papers on related questions could not be opened.

## 0. Conventions

Such colourings exist only for even n, so n >= 2. "u v red" means that the edge uv is red. An alternating
x-y path on all 2n+1 vertices has 2n edges, so its first and last edges have different colours.

*Cycle* always means alternating cycle; its length is 2m with m >= 2. For a cycle C and u in C let rho(u),
beta(u) be the neighbours of u on C along the red and the blue edge of C. The two *classes* A, B of C are the
two sets of alternate vertices of C; rho and beta exchange them. Put sigma = beta rho; on each class sigma is
a cyclic permutation of all its m elements.

*Pieces.* A **red piece** on a vertex set S is an alternating Hamilton path of S whose first and last edges are
blue; it can be inserted in a red edge pq if p–(first vertex) and (last vertex)–q are red. A **blue piece** is
defined with the colours exchanged. For u in C:

- (P1) C minus the edge u rho(u) is a red piece with ends u, rho(u); C minus u beta(u) is a blue piece with
  ends u, beta(u).
- (P2) If u != v are in the same class and uv is red, then C - u rho(u) - v rho(v) + uv is a red piece with ends
  rho(u), rho(v). If uv is blue, then C - u beta(u) - v beta(v) + uv is a blue piece with ends beta(u), beta(v).

*Covers.* A cover consists of an alternating x-y path P = p_0 p_1 ... p_{2r} (x = p_0, y = p_{2r}, r >= 1)
and cycles C_1, ..., C_k, all disjoint, together containing all vertices. The first edge of P may be red or blue.
Let |C_i| = 2m_i, q = m_1 + ... + m_k. Then **n = q + r**.

**Lemma 1.** A cover exists.

*Proof.* We show that for each vertex y the red graph G has a perfect matching of V - y. G is n-regular on 2n+1
vertices, hence connected (each component has at least n+1 vertices). If there is no such matching, Tutte's theorem and
parity give a set T containing y, |T| = t, such that G - T has at least t+1 odd components. A component
with c <= n vertices sends at least c(n+1-c) >= n edges to T; and T sends out at most tn edges. So not all components have
at most n vertices; at most one is larger, it sends at least one edge to T as G is connected, and
the other components (at least t) send at least tn: together more than tn, a contradiction. The same holds for blue.

Take a red perfect matching of V - y and a blue perfect matching of V - x. In their union x and y have degree 1 and
all other vertices have degree 2 with one edge of each colour. QED

**From now on fix a cover with the least number k of cycles among all covers (over both possible
colours of the first edge), and suppose k >= 1. We derive a contradiction.** Exchanging the colours if necessary, P starts
red: p_{2i} p_{2i+1} is red, p_{2i+1} p_{2i+2} is blue.

*Mirror symmetry.* Reversing P and exchanging the colours gives again a minimal cover whose path starts red. It exchanges x
and y, rho and beta. We call this the mirror image.

Minimality gives: no alternating x-y path covers P and one or more of the cycles completely (whatever its first colour), and no
cycle covers two of the C_i.

## 1. Two cycles

C **dominates** D if one class K of C is red to all of D and the other class K' is blue to all of D.
Then every vertex of D is red to exactly half of C.

**Lemma 2.** For any two cycles C, D of the cover, one dominates the other.

*Proof.* Let A, B be the classes of C and A', B' those of D. Put X = A u A', Y = B u B', and direct each edge between X
and Y: red edges from X to Y, blue edges from Y to X. Directed cycles are then alternating cycles; C and D are directed
cycles c_0 -> c_1 -> ... (indices mod a) and d_0 -> d_1 -> ... (mod b); number them so that c_i and d_j are on different sides
iff i+j is odd. *Claim: all edges between C and D that are directed here go from C to D, or all go from D to C.*

If c_i -> d_j then c_{i+1} -> d_{j-1}; otherwise c_i -> d_j -> ... -> d_{j-1} -> c_{i+1} -> ... -> c_i is a cycle on C u D.
By iteration (the shift is a permutation of finite order) the direction is constant on the orbits of (i,j) -> (i+1,j-1),
and thus depends only on t = i+j modulo g = gcd(a,b), t odd. Suppose the claim fails. We may assume b <= a (exchange C and D).
Going around the odd residues mod g we find t such that the direction is C to D for t and D to C for t+2. Choose i+j = t.
For l = 0, ..., b/2 - 1 replace the edge c_{i-2l} -> c_{i-2l+1} of C by

  c_{i-2l} -> d_{j+2l} -> d_{j+2l+1} -> c_{i-2l+1}.

The index sums are t and t+2, so the directions are right; the b/2 <= a/2 edges of C are distinct, and all
vertices of D are used once. This is a cycle on C u D, a contradiction. The claim is proved.

Apply the claim also with A' and B' exchanged. In the first choice "C to D" means A–B' red and B–A' blue, "D to C" means A–B' blue
and B–A' red. In the second choice "C to D" means A–A' red and B–B' blue, "D to C" means A–A' blue and B–B' red. The four
combinations are: A red and B blue to D; B red and A blue to D; B' red and A' blue to C; A' red and B' blue to C. QED

**Lemma 3.** If C dominates D with K red and K' blue to D, then K is a red clique and K' is a blue clique.

*Proof.* If u, v in K and uv is blue, then (P2) gives a blue piece of C with ends beta(u), beta(v) in K', and both are blue to D: insert
it in a blue edge of D. This merges C and D. The other statement follows by exchanging the colours. QED

## 2. One cycle and the path

Let C be a cycle of the cover. Inserting (P1) in edges of P would remove a cycle. So

- (S1) if pq is a red edge of P and pv is red (v in C), then q rho(v) is blue;
- (S2) if pq is a blue edge of P and pv is blue, then q beta(v) is red.

(Both may be used in both directions along P.) Consequences:

- **H+**: if x is red to all of one class of C, call this class B and the other A. Then all p_{even} (including
  x, y) are red to B and all p_{odd} are blue to A.
- **H-**: if y is blue to all of one class, call it A and the other B. Then all p_{even} (including x, y) are blue to A
  and all p_{odd} are red to B.
- **I+**: if p_1 is blue to all of C, then all p_{odd} are blue to C, and p_2, p_4, ..., p_{2r} = y are red to C.
- **I-**: if p_{2r-1} is red to all of C, then all p_{odd} are red to C, and p_0 = x, p_2, ..., p_{2r-2} are blue to C.

If a cycle is both H+ and H-, the names A, B agree. The mirror image exchanges H+ with H- and I+ with I-
(in H the names A and B are exchanged as well).

**Lemma 4.** Every cycle of the cover is of (at least) one of the types H+, H-, I+, I-.

*Proof.* Suppose not. Then

- (a) x has a blue neighbour in A and one in B; y has a red neighbour in A and one in B;
- (b) p_1 has a red neighbour in C; p_{2r-1} has a blue neighbour in C.

For a class K with other class K' consider

- S_K: there is u in K with xu blue and p_{2r-1} beta(u) blue;
- R_K: there is v in K with p_1 v red and y rho(v) red.

*(i) S_K and R_K do not both hold.* Otherwise let u, v be as described, v = sigma^i(u) with 0 <= i < m. The path

  x, [u, rho(u), sigma(u), ..., v], p_1, p_2, ..., p_{2r-1}, [beta(u), ..., rho(v)], y

is alternating and starts blue: the first bracket follows C from u to v, starting by a red and ending by a blue
edge (or u = v); v p_1 is red; p_1 p_2 is blue, ..., p_{2r-2} p_{2r-1} is red; p_{2r-1} beta(u) is blue; the second bracket is the rest of
C, followed in the other direction from beta(u), starting red and ending blue at rho(v) (or a single vertex); rho(v) y is red. It covers P
and C, a contradiction.

*(ii) Transitions.* A transition in K is a v in K with p_1 v red and p_{2r-1} sigma(v) blue. Then w = rho(v) is in K'. By (S1)
on x p_1, xw is blue; by (S2) on p_{2r-1} y, y beta(sigma(v)) = yw is red. Hence R_K holds (with v) and S_{K'} holds (with w,
since beta(w) = sigma(v)).

*(iii) If K has no transition, then K is of one of these kinds:*

- *blue*: p_1 and p_{2r-1} are blue to all of K;
- *red*: p_1 and p_{2r-1} are red to all of K;
- *mixed*: each of p_1, p_{2r-1} has both colours to K, and x is blue and y is red to all of K'.

Proof of (iii). Let F_l = {v in K : p_{2l+1} v red}, 0 <= l <= r-1. By (S1) and (S2), p_{2l+1} z red implies p_{2l} rho(z) blue
and p_{2l-1} sigma(z) red; so sigma(F_l) is contained in F_{l-1}, and |F_{r-1}| <= ... <= |F_0|. No transition means that
sigma(F_0) is contained in F_{r-1}. So all sizes are equal and, with F = F_0,

  F_l = sigma^{-l}(F),  sigma^r(F) = F.

If F is empty or F = K, then K is blue or red. Let F be neither. Then r >= 2 since sigma is transitive on K.

*r >= 3 is impossible.* As F is neither empty nor K, there is u not in F with sigma(u) in F. Let i >= 0 be least with sigma^{i+2}(u) not in F;
i <= m-2 because sigma^m(u) = u. Then sigma^{i+1}(u) is in F. Cut C into the blue pieces
[u, rho(u), sigma(u), ..., rho sigma^i(u)] and [sigma^{i+1}(u), ..., rho sigma^{m-1}(u)] and insert the first in the blue edge p_1 p_2, the second in
the blue edge p_3 p_4. The four new edges are blue: p_1 u since u is not in F; p_2 rho sigma^i(u) by (S1), since sigma^i(u) is in
F_1 = sigma^{-1}(F), i.e. p_3 sigma^i(u) is red; p_3 sigma^{i+1}(u) since sigma^{i+2}(u) is not in F; p_4 rho sigma^{-1}(u) by (S1), since
p_5 sigma^{-1}(u) is red, because sigma(u) is in F and F_2 = sigma^{-2}(F). (p_5 exists as r >= 3.) A path covering P and C: contradiction.

*r = 2.* Now sigma^2(F) = F, so (sigma being an m-cycle) m is even and sigma exchanges F and K \ F. So p_1 and p_3 (whose red
set is sigma(F) = K \ F) have both colours to K. Let v be in K. If v is in F, then x rho(v) is blue by (S1). If v is not in F and x rho(v)
were red, insert the red piece [rho(v), sigma(v)] in the red edge x p_1 and the red piece [rho sigma(v), ..., v] (the rest of C) in the red edge
p_2 p_3. The new edges are red: x rho(v) by assumption; sigma(v) p_1 as sigma(v) is in F; p_2 rho sigma(v) by (S2) on p_1 p_2, as
sigma^2(v) is not in F and beta(sigma^2(v)) = rho sigma(v); v p_3 as v is in K \ F = F_1. Contradiction. So x is blue to rho(K) = K'.
The mirror image has no transition in K either (the condition "p_1 v red, p_3 sigma(v) blue" is its own mirror image), so also y is red to all of K'. This proves (iii).

*(iv) End.* If both classes have a transition, then R_A, S_B, R_B, S_A hold, against (i).

Suppose K has a transition and K' has none. Then R_K and S_{K'} hold by (ii). If K' is blue: x has a blue neighbour u in K, beta(u) is in K',
so S_K holds. If K' is red: y has a red neighbour z in K, v = rho(z) is in K' and p_1 v is red, so R_{K'} holds. If K' is mixed: x is
blue to all of K, and p_{2r-1} has a blue neighbour in K', so S_K holds. Each case contradicts (i).

Suppose no class has a transition. By (b) the classes are not both blue and not both red.

- K red, K' blue: S_K holds (a blue neighbour u of x in K, beta(u) in K') and R_K holds (a red neighbour z of y in K', v = rho(z) in K).
- K mixed, K' blue: R_K holds (p_1 v red for some v in K, and y is red to K'); S_K holds (a blue neighbour u of x in K, beta(u) in K').
- K mixed, K' red: S_{K'} holds (x is blue to K'; choose u in K' with p_{2r-1} beta(u) blue); R_{K'} holds (a red neighbour z of y in
  K, v = rho(z) in K').
- both mixed: x is blue and y is red to all of C; p_{2r-1} has a blue neighbour in B and p_1 a red one in A, so S_A and R_A hold.

Always a contradiction to (i). QED

## 3. Counting and combining the types

Let C be of type H+ or H- and let C dominate D. By definition either B is red and A is blue to D (**concordant**) or A is red and
B is blue to D (**discordant**).

**Lemma 5.** No cycle C of type H+ or H- dominates another cycle concordantly.

*Proof.* Let |C| = 2m. Suppose C dominates some cycle concordantly. By Lemma 3, B is a red clique and A a blue clique. As m >= 2, Lemma 3
also shows that C dominates no cycle discordantly. So for each other cycle C_j, a vertex of B is red to all 2m_j vertices (if C dominates
C_j) or to exactly m_j of them (if C_j dominates C); a vertex of A is blue to at least m_j vertices of C_j in the same way. For type H+, a vertex b of B
has red degree at least (m-1) [in B] + 1 [rho(b)] + (r+1) [even vertices of P] + (q-m) = q+r+1 = n+1, a contradiction. For type H-, a vertex of A
has in the same way blue degree at least n+1. QED

**Lemma 6.** There are no two different cycles C, D of the cover with C of type H+ or I+ and D of type H- or I-.

*Proof.* Suppose there are. By the mirror symmetry we may assume that C dominates D, with K red and K' blue to D (Lemma 2). Denote by
A, B the classes of C and by A_D, B_D those of D if they are named.

*C of type H+.* By Lemma 5 A is red and B blue to D. Insert in the red edge x p_1: x, [b, ..., rho(b)], [c, ..., rho(c)], p_1 with b in B
and c in D, where rho(c) is in B_D if D is of type H-. Here xb is red (H+), rho(b) in A is red to c, and rho(c) p_1 is red (H- or I-); the brackets
are red pieces. This covers P, C, D: contradiction.

*C of type I+ and D of type H-.* Insert in the blue edge p_{2r-1} y: p_{2r-1}, [u, ..., beta(u)], [c, ..., beta(c)], y with beta(u) in K' and beta(c) in A_D.
Here p_{2r-1} is blue to C (I+), beta(u) is blue to D, and beta(c) y is blue (H-). Contradiction.

*C of type I+ and D of type I-.* Take w in D and u in K. The path

  x, [beta(w), ..., rho(w)], p_1, ..., p_{2r-1}, u, w, [beta(u), ..., rho(u)], y,

where the brackets are D - w and C - u, each starting by a red and ending by a blue edge, is alternating and starts blue: x beta(w) is blue (I-),
rho(w) p_1 red (I-), p_{2r-1} u blue (I+), uw red (u in K), w beta(u) blue (beta(u) in K'), rho(u) y red (I+). It covers P, C, D: contradiction. QED

*(The mirror image exchanges the roles "C dominates D" and "D dominates C" in the statement, so the assumption is legitimate.)*

Let E = {p_2, p_4, ..., p_{2r}} and O = {p_1, p_3, ..., p_{2r-1}}; both have r elements.

**Lemma 7.** (1) If some cycle is of type I+, or is of type H+ with B not a red clique, then E is a red clique.
(2) If some cycle is of type H+ with A not a blue clique, then O is a blue clique.

*Proof.* (1) Such a cycle C has a blue piece Q whose ends are blue to all of O: for I+ any piece of (P1); for H+ take uv blue in B and the piece of (P2)
with ends beta(u), beta(v) in A. If p_i p_j (i < j even, i >= 2) were blue, then

  p_0, ..., p_{i-1}, Q, p_{j-1}, p_{j-2}, ..., p_i, p_j, p_{j+1}, ..., p_{2r}

is alternating: p_{i-1} is reached by a red edge and joined to Q by a blue one; Q joins p_{j-1} by a blue edge, p_{j-1} p_{j-2} is red, ..., p_{i+1} p_i is
red, p_i p_j is blue, and p_j p_{j+1} is red (or p_j = y). Contradiction.

(2) Take uv red in A; (P2) gives a red piece Q with ends rho(u), rho(v) in B, which are red to all even vertices of P. If p_i p_j (i < j odd) were red,
the same sequence p_0, ..., p_{i-1}, Q, p_{j-1}, ..., p_i, p_j, ..., p_{2r} is alternating, with the colours exchanged. Contradiction. QED

## 4. End of the proof

By Lemma 4 every cycle has a type, and by Lemma 6 and the mirror symmetry we may assume that **every cycle is of type H+ or I+**. (For k = 1 this is just the mirror
symmetry.)

**(1) If C is of type H+, then B is not a red clique.** Let |C| = 2m. If C dominates some cycle, then discordantly (Lemma 5), so B is a
blue clique (Lemma 3) with m >= 2 vertices. If C dominates no cycle and B is a red clique, then a vertex of B has red degree at least
(m-1) + 1 + (r+1) + (q-m) = n+1, impossible.

**(2) E is a red clique and all cycles are of type H+.** The first statement is Lemma 7(1). Hence y has red degree at least
(r-1) + sum of m_j over the cycles of type H+ + sum of 2m_j over the other cycles, and this is at most n = q + r. So the sum of m_j over the cycles that are not of type H+ is at most 1, i.e.
there are none.

**(3) k = 1.** Otherwise some C_i dominates some C_j (Lemma 2), discordantly by Lemma 5: A_i is red and B_i blue to C_j, and A_i is a red clique, thus not a
blue one. By Lemma 7(2) O is a blue clique. So every p in O has blue degree at least (r-1) [O] + 1 [the next vertex of P] + q [all A_l] = n; hence all
its other edges are red, in particular O is red to every B_l. Insert in the red edge x p_1 the red pieces [b, ..., rho(b)] of C_i with b in B_i and
[c, ..., rho(c)] of C_j with rho(c) in B_j: xb is red (H+), rho(b) c is red as rho(b) is in A_i, rho(c) p_1 is red. Contradiction.

**(4) k = 1 is impossible.** Let C be the only cycle, |C| = 2m, n = m + r.

A is not a blue clique: otherwise a vertex of A has blue degree at least (m-1) + 1 + r = n [A, beta(a), O], so A is red to all even vertices of P, and y has red degree at least
2m + (r-1) > m + r. So O is a blue clique (Lemma 7(2)), and as in (3) every vertex of O has blue degree at least (r-1) + 1 + m = n, so O is red to B.

*r >= 2.* The vertex p_2 has red degree at least (r-1) [E] + 1 [p_3] + m [B] = n, so p_2 is blue to A. By (1) there are u, v in B with uv blue. The blue piece
of (P2) has its ends beta(u), beta(v) in A, and can be inserted in the blue edge p_1 p_2. Contradiction.

*r = 1.* Now P = x p_1 y and n = m+1. Each v in B is red to x, y, p_1 and rho(v); were it red to all of B - v, its red degree would be at least m+3 > n. So there is u in B with uv blue.
The blue piece of (P2) with ends beta(u), beta(v) cannot be inserted in the blue edge p_1 y. As p_1 beta(u) is blue, y beta(v) is red. Since v was any vertex of B, y is red to all of A; it is red to B as
well. So the red degree of y is at least 2m > m+1 = n, a contradiction.

Hence k = 0, and the cover is an alternating Hamilton path with ends x and y. **QED**

## 4a. A shorter end of the proof (this is the version in `solution.lean`)

Steps (2)-(4) above can be replaced by one count; Lemma 7(2) is then not needed. Lemma 5 is replaced by its vertexwise form:

**(1')** *If C is of type H+, every b in B has a blue neighbour in B.* Otherwise b is red to B - b. For each other cycle C_j, b is red to at least m_j
vertices of C_j: this is clear if C_j dominates C, and if C dominates C_j then B is a clique by Lemma 3, a red one because b is red to B - b, so B is red to C_j.
So b has red degree at least (m-1) + 1 + (r+1) + (q-m) = n+1, impossible. In particular B is not a red clique, and if C dominates D then A is
red and B is blue to D (this is all that is used of Lemma 5 in Lemma 6).

**(2')** By Lemma 7(1) E is a red clique. Let C be any cycle, |C| = 2m. *Then y is red to all of C.* For type I+ this is known. For type H+, y is red to B; for
a in A let b be the vertex of B with beta(b) = a, and take b' in B with bb' blue by (1'). The blue piece of (P2) has the ends a = beta(b) and beta(b') in A. Both are blue to
p_{2r-1}, so inserting the piece in the blue edge p_{2r-1} y is impossible only if ya is red.

**(3')** y is red to p_2, ..., p_{2r-2}, to all 2m vertices of C and to at least m_j vertices of every other C_j. So n >= (r-1) + 2m + (q-m) = n - 1 + m, i.e.
m <= 1, a contradiction. QED

## 5. Computer checks (independent of the proof)

- `sat_check.py`: SAT encodings which contain *only the surgeries used above*.
  `K m r`: Lemma 4, for m = 2..6, r = 1..5. `D m m'`: Lemma 2, eleven pairs up to (5,5), (4,6). `G r m_1 m_2 ...`: a regular colouring with a cover of this shape
  and no possible surgery. All are unsatisfiable. The runs of `G` include every shape (r; m_1, ..., m_k) for n = 4, 6 and 8, so
  the theorem is checked by computer for K_9, K_13 and K_17 completely, given Lemma 1; for n = 10 many shapes were run.
- `pc_both.py`, `classify.py`, `surv.py`: all colourings between P and C that admit no alternating Hamilton x-y path on P u C at all (small m, r). They agree with Lemma 4.
- `proof_algorithm.py`: the proof as an algorithm on random and on structured regular colourings, 9 to 21 vertices, each surgery validated:
  more than 100000 runs, never stuck.
- `pc_struct.py`, `bt.py`, `sv.py` were used for exploration only.

## 6. What remains uncertain; references

- The theorem is formalised in Lean 4 with Mathlib (`solution.lean`): statement, Lemma 1 (from Mathlib's Tutte theorem), Lemmas 2, 3, 4, 6, 7(1) and Section 4a.
  It uses only the standard axioms. What remains uncertain is novelty.
- Novelty. Our tracker lookup and web searches found no answer. Several searches (Zenodo, Palomar, citations, part of GitHub) were blocked or rate-limited. The following papers
  treat closely related questions and **could not be opened**; a known characterisation there might imply the result, though only extracts or titles were seen:
  - J. Bang-Jensen, Y. Manoussakis, *Weakly Hamiltonian-connected vertices in bipartite tournaments*, J. Combin. Theory Ser. B 63 (1995) (cited from memory);
  - Y. Manoussakis, *Alternating paths in edge-colored complete graphs*, Discrete Appl. Math. (1995);
  - W. S. Chou, Y. Manoussakis, O. Megalakaki, M. Spyratos, Zs. Tuza, *Paths through fixed vertices in edge-colored graphs*, Math. Inform. Sci. Humaines 127 (1994);
  - J. Bang-Jensen, G. Gutin, *Alternating cycles and paths in edge-coloured multigraphs: a survey*, Discrete Math. 165/166 (1997) 39–60;
  - M. Bánkfalvi, Zs. Bánkfalvi, *Alternating Hamiltonian circuit in two-coloured complete graphs*, Theory of Graphs (Tihany 1966), 1968, 11–18.
- Lemma 2 is, in substance, the known domination statement behind the theorem of Bánkfalvi and Bánkfalvi; the direct proof is given for completeness.
