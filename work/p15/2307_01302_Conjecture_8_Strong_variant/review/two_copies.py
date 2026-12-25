"""Exercises step 3 where W contains pairs NOT equivalent to R: two copies of a 4-state local example {a,b},
letters a,b acting on copy 1 only, and a swap of the copies. Only facts 0a,0b are needed for steps 3-5."""
import itertools
def gen(L,n):
    G={tuple(range(n))};q=list(G)
    for f in q:
        for t in L:
            h=tuple(t[x] for x in f)
            if h not in G: G.add(h);q.append(h)
    return G
def local(L,n):
    G=gen(L,n);k=min(len(set(f)) for f in G);I=[f for f in G if len(set(f))==k]
    ok=set().union(*map(set,I))==set(range(n)) and len({tuple(m[x] for m in I) for x in range(n)})==n
    return ok,I,k
a=(1,0,0,1); tested=0
for b in itertools.product(range(4),repeat=4):
    ok,I,k=local([a,b],4)
    if not ok or k==1: continue
    ext=lambda t: tuple(t)+(4,5,6,7)
    A=ext(a); L=[A,ext(b),(4,5,6,7,0,1,2,3)]
    ok,I,k=local(L,8)
    if not ok: print(b,'0a/0b fail');continue
    e=tuple(A[x] for x in A)
    assert tuple(e[x] for x in e)==e
    key=lambda p: tuple(tuple(sorted((m[p[0]],m[p[1]]))) for m in I)
    K={p:key(p) for p in itertools.combinations(range(8),2) if all(m[p[0]]!=m[p[1]] for m in I)}
    vals=list(K.values()); W=[p for p in K if vals.count(K[p])>1]; R=K[0,1]
    non=[p for p in W if K[p]!=R]
    im=lambda p: tuple(sorted((A[p[0]],A[p[1]])))
    assert all(e[x]==x for p in non for x in p)
    assert all(im(p) in W for p in W)
    assert all(K[p]==K[q] for p in W for q in W if K[im(p)]==K[im(q)])
    assert all(K[p]==R for p in K if max(p)<4)
    tested+=1; print('b =',b,'rank',k,'|I| =',len(I),'|W| =',len(W),'not ~R:',len(non),'steps 3,4,5,(C) hold')
print('tested',tested)
