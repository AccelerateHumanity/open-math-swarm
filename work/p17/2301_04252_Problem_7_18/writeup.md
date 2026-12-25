# Problem 7.18 of arXiv:2301.04252: both converses fail

**Source.** J. Araújo et al., *Conjugacy in Abstract Semigroups, Transformation and Diagram Monoids, and Conjugacy Growth*, arXiv:2301.04252v3, Theorem 2.16 and Problem 7.18.

**Verbatim.** "Regarding Theorem 2.16, do either of the converse implications (2) => (1) or (3) => (2) hold? (They cannot both hold.)"

**Definitions.** S is a semigroup, S^1 is S with an identity adjoined if needed.
- a ~n b: there are g, h in S^1 with ag = gb, bh = ha, hag = b, gbh = a.
- a <= b: there are s, t in S^1 with sa = a = sb and at = a = bt.
- Left stable: a in S^1ab implies ab in S^1a. Right stable: a in baS^1 implies ba in aS^1. Stable: both.
- (1) S is stable. (2) ~n intersected with <= is the identity relation. (3) S contains no isomorphic copy of the bicyclic monoid.

**Verdict.** Neither converse holds. The Lean checker accepted the proof (`solution.lean`, theorem `solution : ¬ Statement`, where `Statement` says that at least one converse holds for all semigroups).

## (2) does not imply (1)

Let S be the set of injective, non-surjective maps N -> N (N includes 0) under composition, (fg)(n) = f(g(n)). It is closed: fg is injective, and if fg were surjective, so would f be.

*The order <= is equality on S, so (2) holds.* Let a <= b, with t in S^1, at = a = bt. If t is in S, then a(t(n)) = a(n) for all n, and a is injective, so t is the identity map, which is surjective: contradiction. So t is the adjoined 1 and a = bt = b. (Both relations are reflexive, so the intersection is exactly equality.)

*S is not right stable.* Let a(n) = 4n, s(n) = 2n, and b(n) = n/2 if 4 | n, b(n) = 2n+1 otherwise. All three are injective and miss 1 (b takes even values on multiples of 4 and odd values >= 3 elsewhere). Then b(a(s(n))) = b(8n) = 4n = a(n), so a = bas is in baS^1. But (ba)(1) = b(4) = 2 is not a multiple of 4, while every element of aS^1 has all its values in 4N. So ba is not in aS^1.

## (3) does not imply (2)

Let T = {x_i, y_i : i >= 1} with x_i x_j = x_{i+j}, x_i y_j = y_j x_i = y_j, y_i y_j = y_{i+j}. This is a commutative semigroup: a product containing some y is y with the sum of the y-indices, and a product of x's is x with the sum of the indices. It has no idempotent, since squaring doubles the index.

Let M be any monoid with elements p, q such that pq = 1 and qp != 1 (Lean uses all maps N -> N, with p the predecessor map, p(0) = 0, and q the successor map). Let S = M x T.

*(3) holds.* An idempotent of S would project to an idempotent of T, so S has none. The bicyclic monoid has an idempotent, its identity, so it does not embed in S.

*(2) fails.* Put e = qp, so ee = e, eq = q, pe = p. Write x = x_1, y = y_1, and let
a = (e, y), b = (1, y), g = (q, x), h = (p, x), s = t = (e, x).
In every product below the T-component is y, since exactly one factor has T-component y and the others have x. The M-components are:
- ag: eq = q, and gb: q.
- bh: p, and ha: pe = p.
- hag: peq = pq = 1, so hag = b.
- gbh: qp = e, so gbh = a.
- sa, at: ee = e; sb, bt: e. So sa = a = sb and at = a = bt.

Hence a ~n b and a <= b, but a != b because qp != 1.

## Convention for S^1

The paper takes S^1 = S when S has an identity; Lean always adjoins a new one. For a, b in S this changes none of the relations: sending the new 1 to the old identity is a homomorphism S^1 -> S fixing S. Lean proves this for ~n (`natConj_iff_of_identity`); the same argument works for the others. It is also irrelevant here, because neither example has an identity (neither has an idempotent).

## Checks

The Lean proof was accepted with axioms propext and Quot.sound only. Independent numerical check of both examples (prints `ok`):

```python
# numeric sanity check of both examples
b=lambda n: n//2 if n%4==0 else 2*n+1
a=lambda n:4*n
s=lambda n:2*n
R=range(5000)
assert all(a(n)==b(a(s(n))) for n in R); assert len({b(n) for n in R})==5000
assert 1 not in {b(n) for n in R}; assert b(a(1))==2
# bicyclic monoid (i,j)=q^i p^j, times T
def B(u,v):
    m=min(u[1],v[0]); return (u[0]+v[0]-m,u[1]+v[1]-m)
def T(u,v):
    if u[0]==v[0]: return (u[0],u[1]+v[1])
    return u if u[0]=='y' else v
def M(*l):
    r=l[0]
    for z in l[1:]: r=(B(r[0],z[0]),T(r[1],z[1]))
    return r
x,y=('x',1),('y',1)
A=((1,1),y);C=((0,0),y);g=((1,0),x);h=((0,1),x);S=((1,1),x)
assert M(A,g)==M(g,C) and M(C,h)==M(h,A) and M(h,A,g)==C and M(g,C,h)==A
assert M(S,A)==A==M(S,C)==M(A,S)==M(C,S) and A!=C
E=[(c,i) for c in 'xy' for i in (1,2,3)]
assert all(T(T(p,q),r)==T(p,T(q,r)) for p in E for q in E for r in E) and all(T(p,p)!=p for p in E)
print("ok")
```

## Provenance and uncertainty

The strategy (injective maps of Baer-Levi type for the first example, an idempotent-free semigroup over the bicyclic monoid for the second) came from the project's own preliminary sketch. The first example here is not a Baer-Levi semigroup, since the complements of the ranges may be finite, and the second replaces the sketched presentation with an explicit product.

The mathematics is settled; novelty is not certain. Of the GitHub search hits, a roadmap pull request in facebookresearch/atlas-lean could not be opened itself; the current repository contains no mention of this paper, natural conjugacy or the Mitsch order. No earlier solution was found by web search or in arXiv:2411.16284 and arXiv:2605.00041 (text searched, neither treats this problem). GitHub search was partly rate limited. Zenodo, the Palomar registry, citation lists and the journal version (J. Algebra 705, 2026) could not be opened. The examples are elementary, so they may be known.

## References

- arXiv:2301.04252v3, Theorem 2.16, Problem 7.18.
- T. Jack, *Answering Five Open Problems Involving Semigroup Conjugacy*, arXiv:2411.16284.
