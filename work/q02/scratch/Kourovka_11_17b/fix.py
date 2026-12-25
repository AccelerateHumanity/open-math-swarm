# more transvections for the F_2 groups whose first 13-14 transvections generated proper subgroups; adds J1
import random
src=open('gens.py').read().split("import os;os.makedirs")[0]; exec(src); random.seed(5)
def forms(name,n,f,B,iso,tv,step):
    P=[v for v in f.pts(n) if iso(v)];T=[v for v in f.pts(n) if tv(v)];g=[]
    for t in random.sample(T,40):
        g.append(act(f,P,lambda v:tuple((a+B[0](v,t)*b)%2 for a,b in zip(v,t))))
    out(name,g)
S(6,2,1);S(8,2,1)
def O(n,minus):
    f=F(2,1);m=n//2
    def Q(v):
        r=sum(v[i]*v[m+i] for i in range(m))
        if minus:r+=v[0]+v[m]
        return r%2
    h=lambda u,v:(Q(u)+Q(v)+Q([a^b for a,b in zip(u,v)]))%2
    P=[v for v in f.pts(n) if Q(v)==0]; T=[v for v in f.pts(n) if Q(v)==1]
    r=[act(f,P,lambda v:tuple(a^(h(v,t)&b) for a,b in zip(v,t))) for t in random.sample(T,40)]
    out(f"O{n}{'-' if minus else '+'}_2",[[r[i+1][x] for x in r[i]] for i in range(39)])
O(8,True);O(10,True);O(8,False);O(10,False)
# J1: orbit of the line fixed by an element of order 11
f=F(11,1)
Y=[[int((i+1)%7==j) for j in range(7)] for i in range(7)]
Z=[[-3,2,-1,-1,-3,-1,-3],[-2,1,1,3,1,3,3],[-1,-1,-3,-1,-3,-3,2],[-1,-3,-1,-3,-3,2,-1],[-3,-1,-3,-3,2,-1,-1],[1,3,3,-2,1,1,3],[3,3,-2,1,1,3,1]]
mm=lambda A,B:[[sum(a*b for a,b in zip(r,c))%11 for c in zip(*B)] for r in A]
I=mm(Y,[[int(i==j) for j in range(7)] for i in range(7)]);I=[[int(i==j) for j in range(7)] for i in range(7)]
def order(A):
    k=1;B=A
    while B!=I:
        B=mm(B,A);k+=1
        if k>200:return None
    return k
print('orders',order(Y),order(Z),order(mm(Y,Z)))
W=I
while True:
    W=mm(W,random.choice([Y,Z]))
    if order(W)==11:break
N=[[(W[i][j]-I[i][j])%11 for j in range(7)] for i in range(7)]
K=I
last=None
while any(map(any,K)):last=K;K=mm(K,N)
v=next(tuple(r) for r in last if any(r))   # v*N=0
ap=lambda v,M:tuple(sum(v[i]*M[i][j] for i in range(7))%11 for j in range(7))
assert ap(v,W)==v
l=[f.norm(v)];o={l[0]:0}
for u in l:
    for M in(Y,Z):
        w=f.norm(ap(u,M))
        if w not in o:o[w]=len(l);l.append(w)
    assert len(l)<5000
out('J1',[[o[f.norm(ap(u,M))] for u in l] for M in(Y,Z)]);print('J1 degree',len(l))
