"""Independent check of route C's E8 example, in the standard coordinates of R^8 (all vectors doubled, exact integers).
Reflections are 8x8 signed permutations of the 240 roots; length = number of positive roots sent to negative roots."""
import itertools
# Bourbaki simple roots of E8, doubled
def e(*p):
    v=[0]*8
    for i,s in p: v[i-1]+=2*s
    return tuple(v)
S=[(1,-1,-1,-1,-1,-1,-1,1),e((1,1),(2,1)),e((2,1),(1,-1)),e((3,1),(2,-1)),e((4,1),(3,-1)),e((5,1),(4,-1)),e((6,1),(5,-1)),e((7,1),(6,-1))]
roots=[e((i,a),(j,b)) for i in range(1,9) for j in range(i+1,9) for a in(1,-1) for b in(1,-1)]
roots+=[v for v in itertools.product((1,-1),repeat=8) if v.count(-1)%2==0]
assert len(set(roots))==240
dot=lambda u,v:sum(a*b for a,b in zip(u,v))      # (root,root)=8 here
idx={r:i for i,r in enumerate(roots)}
rho=(0,2,4,6,8,10,12,46)                           # 2rho-vector (Bourbaki) , pairs to 1 (x4) with every simple root
assert all(dot(rho,s)==4 for s in S)
pos=[r for r in roots if dot(rho,r)>0]; assert len(pos)==120
def refl(a):  # as permutation of root indices
    out=[]
    for r in roots:
        c=dot(a,r); assert c%4==0
        out.append(idx[tuple(x-(c//4)*y for x,y in zip(r,a))])
    return tuple(out)
vec=lambda w:tuple(sum(int(c)*s[k] for c,s in zip(w,S)) for k in range(8))
words="11121111 01122111 12232211 12232221 11222211 11122221 11232221 11222221 12233221 22343221 22344321 12343221 12343321 12354321 23465431".split()
A=[vec(w) for w in words]; th=vec("23465432")
assert th==(0,0,0,0,0,0,2,2) and max(pos,key=lambda r:dot(rho,r))==th
assert all(a in pos for a in A) and th not in A and len(set(A))==15
print("pairings/4:",sorted({dot(a,b)//4 for a,b in itertools.combinations(A,2)}))
# simply laced: a,b roots, x a+y b root with x,y>0 real, a!=+-b  iff (a,b)=-1; brute check through membership of a+b too
assert not any(tuple(x+y for x,y in zip(a,b)) in idx for a,b in itertools.combinations(A,2))
w=tuple(range(240)); P=[idx[p] for p in pos]; isneg=[dot(rho,r)<0 for r in roots]; L=[0]
for a in A:
    t=refl(a); w=tuple(w[t[i]] for i in range(240)); L.append(sum(isneg[w[i]] for i in P))
print("lengths",L); assert all(x<y for x,y in zip(L,L[1:])) and w==refl(th)
# palindromic? and the reflections, printed as reduced words for the formalisation
print("OK")
