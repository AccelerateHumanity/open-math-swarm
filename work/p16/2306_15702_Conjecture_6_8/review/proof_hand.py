# Reduction of the finite check by symmetry: only v=(r,0),(r,1),(r,2) need counting. Also a 4-valent example.
from itertools import permutations, product
from collections import Counter
P=sorted(permutations(range(3))); mul=lambda p,q:tuple(p[i] for i in q)
M=lambda x,y:(mul(x[0],y[0]),(x[1]+y[1])%4)
V=list(product(P,range(4))); e=((0,1,2),0); inv=lambda g:next(h for h in V if M(g,h)==e)
r=(1,2,0);r2=(2,0,1);s=(0,2,1);t=(1,0,2)
def lengths(S):
    l={e:0};f=[e]
    while f:
        g=[]
        for x in f:
            for c in S:
                y=M(x,c)
                if y not in l:l[y]=l[x]+1;g.append(y)
        f=g
    return l
S=[(r,0),(r2,0),(s,1),(s,3),(t,2)]
l=lengths(S); assert len(l)==24
for p in P: print(p,[l[(p,z)] for z in range(4)])
al=lambda x:(x[0],-x[1]%4)
assert {al(x) for x in S}==set(S) and all(al(M(x,y))==M(al(x),al(y)) for x in V for y in V)
H=lambda g:Counter(l[x]-l[M(inv(g),x)] for x in V)
for p in P:
    if mul(p,p)==(0,1,2):
        for z in range(4): h=H((p,z)); assert all(h[k]==h[-k] for k in h.copy())
for z in range(4):
    g=(r,z); print('v =',g,sorted(H(g).items())); print('   d(x,v):',[[l[M(inv(g),(p,k))] for k in range(4)] for p in P])
