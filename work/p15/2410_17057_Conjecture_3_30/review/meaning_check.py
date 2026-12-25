"""Independent check of the meaning of Swarm.Statement against arXiv:2410.17057.
Compares the three placements of the adjacency bar in 231, the paper's worked examples,
the mesh-pattern description (Theorem 3.28) and the large Schroeder numbers."""
from itertools import permutations, combinations
def vinc(p, adj):          # containment read top to bottom; adj = positions i with i,i+1 adjacent
    def f(w):
        for I in combinations(range(len(w)), len(p)):
            if all(I[i+1]==I[i]+1 for i in adj):
                v=[w[i] for i in I]
                if all((v[i]<v[j])==(p[i]<p[j]) for i in range(len(p)) for j in range(i)): return True
        return False
    return f
def SC(bad,t):
    out,st=[],[]           # st: bottom ... top
    for x in t:
        while st and bad((st+[x])[::-1]): out.append(st.pop())
        st.append(x)
    return out+st[::-1]
W=lambda t: SC(vinc((2,1),()),t)
# worked example of the introduction, Figures 1-4
print("figures 1-4:",[''.join(map(str,SC(vinc((1,2,3),a),[5,1,4,3,6,2]))) for a in ((),(0,1),(0,),(1,))])
B={'classical 231':(), '(23)1':(0,), '2(31)':(1,), 'consecutive 231':(0,1)}
for k,a in B.items():
    b=vinc((2,3,1),a)
    print(k,"25314 ->",SC(b,[2,5,3,1,4]),"2413 ->",SC(b,[2,4,1,3]),
      "counts n=0..7:",[sum(W(SC(b,t))==sorted(t) for t in permutations(range(1,n+1))) for n in range(8)])
def mesh(t):               # contains 2413 with squares (1,0),(2,1),(2,2) empty
    n=len(t)
    for i,j,k,l in combinations(range(n),4):
        a,b,c,d=t[i],t[j],t[k],t[l]
        if c<a<d<b:
            v=[0,c,a,d,b,n+1]
            if not any(v[0]<t[m]<v[1] for m in range(i+1,j)) and not any(v[1]<t[m]<v[3] for m in range(j+1,k)): return True
    return False
c1324=vinc((1,3,2,4),()); b=vinc((2,3,1),(0,))
for n in range(8):
    assert all((W(SC(b,t))==sorted(t))==(not c1324(t) and not mesh(t)) for t in permutations(range(1,n+1)))
print("Theorem 3.28 agrees with the (23)1 class for n<=7")
