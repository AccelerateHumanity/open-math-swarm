import random,sys
from collections import Counter,defaultdict
k=int(sys.argv[1]);M=1<<k;V=M*M;m=M-1
b=lambda x,y:(bin((x>>k)&(y&m)).count('1')+bin((y>>k)&(x&m)).count('1'))&1
B=[[b(x,y) for y in range(V)] for x in range(V)]
def N(A):
    A=list(A);return len(A)*M//2-sum(B[A[i]][A[j]] for i in range(len(A)) for j in range(i))
def fold(A,z): return {x for x in A if not B[x][z]}|{x^z for x in A if not B[x][z]}
def inv(A):
    # invariant: degree profile in/out
    d=[sum(B[x][a] for a in A) for x in range(V)]
    return (len(A),tuple(sorted(Counter(d[x] for x in A).items())),tuple(sorted(Counter(d[x] for x in range(V) if x not in A).items())))
orb={}
def rec(A):
    i=inv(A)
    if i not in orb: orb[i]=[frozenset(A),0]
    orb[i][1]+=1
random.seed(3)
if k==2:
    for q in range(1,1<<V,2):
        A=[i for i in range(V) if q>>i&1]
        if N(A)==M*M//2: rec(A)
else:
    for t in range(int(sys.argv[2])):
        A={0}|{x for x in range(1,V) if random.random()<random.random()*4/M}
        d=[sum(B[x][a] for a in A) for x in range(V)]
        for sweep in range(400):
            ch=[x for x in range(1,V) if (M//2-d[x])*(-1 if x in A else 1)>=0]
            up=[x for x in ch if d[x]!=M//2]
            if not ch: break
            if not up and sweep>60: break
            x=random.choice(up or ch); s=-1 if x in A else 1
            A^={x}
            for y in range(V): d[y]+=s*B[x][y]
        if N(A)==M*M//2: rec(A)
for i,(A,c) in sorted(orb.items(),key=lambda t:t[0][0]):
    n0=N(A);feat=defaultdict(Counter)
    for z in range(1,V):
        P=[x for x in A if not B[x][z]];Dd=[x for x in P if x^z in A];Sg=[x for x in P if x^z not in A]
        feat[N(fold(A,z))-n0][('in' if z in A else 'out','d',len(A)-len(P),'D',len(Dd),'S',len(Sg),'eS',len(Sg)*M//2-N(Sg))]+=1
    print('size',i[0],'count',c,'deg in',i[1],'out',i[2]);print('   ',sorted(A))
    for g in sorted(feat,reverse=True)[:3 if k>2 else 9]: print('    G=%d'%g,dict(feat[g]) if k==2 else list(feat[g].items())[:6])
