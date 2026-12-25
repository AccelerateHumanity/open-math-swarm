"""Independent recheck (reviewer, PROOF part). Order = transitive closure of elementary
exchanges in the WHOLE orbit S_5(3,3,2,1,1) (no tableau criterion), then restricted to D_S."""
from itertools import permutations, combinations
lam=(3,3,2,1,1)
orbit=sorted(set(permutations(lam)))
def up(a):
    for i,j in combinations(range(5),2):
        if a[i]>a[j]:
            b=list(a); b[i],b[j]=b[j],b[i]; yield tuple(b)
def reach(a):
    seen={a}; st=[a]
    while st:
        for y in up(st.pop()):
            if y not in seen: seen.add(y); st.append(y)
    return seen
R={a:reach(a) for a in orbit}
assert all(not(b in R[a] and a in R[b]) for a in orbit for b in orbit if a!=b)
D=[d for d in orbit if d[1]>=d[2]>=d[3]]
elt=['33211','33112','32113','23311','23113','13321','13312','13213']
s=lambda d:''.join(map(str,d))
assert sorted(map(s,D))==sorted(elt)
E=[tuple(map(int,x)) for x in elt]
lt=lambda a,b:a!=b and b in R[a]
comp=lambda a,b:a==b or lt(a,b) or lt(b,a)
N=lambda a,n,c:sum(1 for k in range(n+1) if a[k]>=c)
T=lambda a,b:all(N(b,n,c)<=N(a,n,c) for n in range(5) for c in range(4))
print("size",len(E)," count test == order on D_S:",all(T(a,b)==(b in R[a]) for a in E for b in E),
      " on whole orbit:",all(T(a,b)==(b in R[a]) for a in orbit for b in orbit))
print("covers",[(s(a),s(b)) for a in E for b in E if lt(a,b) and not any(lt(a,c) and lt(c,b) for c in E)])
print("incomparable",[(s(a),s(b)) for a,b in combinations(E,2) if not comp(a,b)])
# maximal chains by brute force over all 2^8 subsets
ch=[frozenset(c) for r in range(9) for c in combinations(range(8),r) if all(comp(E[i],E[j]) for i,j in combinations(c,2))]
mx=[c for c in ch if not any(c<d for d in ch)]
print("maximal chains",[sorted(c) for c in mx])
# key1/key2 of the Lean file
for F in ({0,1,2,4,7},{0,3,5,6,7}):
    assert frozenset(F) in mx
    for g in range(8):
        for x in range(8):
            if all(T(E[h],E[x]) or T(E[x],E[h]) for h in F if h!=g): assert x in F
print("key1,key2 ok; intersections",[(sorted(a),sorted(b),len(a&b)) for a,b in combinations(mx,2)])
# all orders of the facets, shelling condition computed from full face sets
faces=lambda F:{frozenset(c) for r in range(len(F)+1) for c in combinations(sorted(F),r)}
def shelling(o):
    for j in range(1,len(o)):
        I=faces(o[j])&set().union(*(faces(f) for f in o[:j]))
        if any(len(G)!=len(o[j])-1 for G in I if not any(G<H for H in I)): return False
    return True
print("shellings, all orders:",sum(shelling(o) for o in permutations(mx)),"of 24")
P=[c-{0,7} for c in mx]
print("shellings of proper part:",sum(shelling(o) for o in permutations(P)),"of 24")
# sanity of the shelling test: Example 2.40, lambda=3221, d1>=d2
O4=sorted(set(permutations((3,2,2,1)))); 
def up4(a):
    for i,j in combinations(range(4),2):
        if a[i]>a[j]:
            b=list(a); b[i],b[j]=b[j],b[i]; yield tuple(b)
def r4(a):
    S={a};st=[a]
    while st:
        for y in up4(st.pop()):
            if y not in S:S.add(y);st.append(y)
    return S
Q=[d for d in O4 if d[0]>=d[1]]; c4=lambda a,b:b in r4(a) or a in r4(b)
C=[frozenset(c) for r in range(len(Q)+1) for c in combinations(range(len(Q)),r) if all(c4(Q[i],Q[j]) for i,j in combinations(c,2))]
M=[c for c in C if not any(c<d for d in C)]
cv=[(s(a),s(b)) for a in Q for b in Q if a!=b and b in r4(a) and not any(c!=a and c!=b and c in r4(a) and b in r4(c) for c in Q)]
print("Example 2.40 covers",cv)
print("Example 2.40: elements",[s(q) for q in Q],"maximal chains",[sorted(c) for c in M],"shellings",sum(shelling(o) for o in permutations(M)))
