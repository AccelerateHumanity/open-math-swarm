# (1) builds G(Z/5, J={1,2,3,4}) and its quotient by <u>; (2) 4x4 matrices over F_3 with z=-1
# (3) brute-force radical test: minimal quotient orders for all cyclic Z/p, p<=8, compared with |G|
import itertools
n=5
def mk(n,J):
    # elements (e,s,h): z^e * prod_{i increasing} a_i^{s_i} * t^h
    def mulN(x,y):
        e=x[0]^y[0]
        for i in range(n):
            if y[1]>>i&1:
                for j in range(i+1,n):
                    if x[1]>>j&1 and (j-i)%n in J: e^=1
        return (e,x[1]^y[1])
    def act(h,x):
        r=(x[0],0)
        for i in range(n):
            if x[1]>>i&1: r=mulN(r,(0,1<<((i+h)%n)))
        return r
    def mul(x,y):
        m=mulN(x[:2],act(x[2],y[:2])); return (m[0],m[1],(x[2]+y[2])%n)
    return mul
mul=mk(5,{1,2,3,4})
E=[(e,s,h) for e in (0,1) for s in range(32) for h in range(5)]
one=(0,0,0); z=(1,0,0); a=(0,1,0); t=(0,0,1); u=(0,31,0)
# associativity in full, 320^3 with integer tables
idx={x:i for i,x in enumerate(E)}
import numpy as np
T=np.array([[idx[mul(x,y)] for y in E] for x in E])
assert all((T[T[i]]==T[i][T]).all() for i in range(320))
assert mul(u,u)==one and all(mul(u,x)==mul(x,u) for x in E) and u not in (one,z)
print("order",len(E),"u central involution, quotient order",len({frozenset((x,mul(x,u))) for x in E}))
# matrices
X=np.array([[0,1],[1,0]]);Z=np.array([[1,0],[0,-1]]);W=X@Z;I2=np.eye(2,dtype=int)
g=[np.kron(X,I2),np.kron(Z,I2),np.kron(W,W),np.kron(W,X+Z),np.kron(W,X-Z)]
I4=np.eye(4,dtype=int)
for i in range(5):
    for j in range(5):
        P=g[i]@g[j]; Q=g[j]@g[i]
        assert ((P-I4)%3==0).all() if i==j else ((P+Q)%3==0).all()
# solve T g_i = g_{i+1} T over F3 by elimination
rows=[]
for i in range(5):
    A=np.kron(I4,g[i].T)-np.kron(g[(i+1)%5],I4); rows+=list(A%3)
M=[list(map(int,r)) for r in rows]; piv=[];r=0
for c in range(16):
    p=next((k for k in range(r,len(M)) if M[k][c]%3),None)
    if p is None: continue
    M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[x*q%3 for x in M[r]]
    for k in range(len(M)):
        if k!=r and M[k][c]: f=M[k][c]; M[k]=[(x-f*y)%3 for x,y in zip(M[k],M[r])]
    piv.append(c); r+=1
free=[c for c in range(16) if c not in piv]; print("free",free)
v=[0]*16; v[free[0]]=1
for k,c in enumerate(piv): v[c]=-M[k][free[0]]%3
S=np.array(v).reshape(4,4)
P=S@S@S@S@S%3
if P[0][0]==2: S=-S%3
assert ((np.linalg.matrix_power(S,5)-I4)%3==0).all()
print("t=",S.tolist()); print("a=",(g[0]%3).tolist())
# exact minimum over central W in cyclic case: enumerate invariant subgroups of the preimage of the radical avoiding z
def table(p):
    for k in range(1,1<<(p-1)):
        J={i for i in range(1,p) if k>>(i-1)&1}
        if any((p-j) not in J for j in J): continue
        if any({(j+d)%p for j in J}==J for d in range(1,p)): continue
        mul=mk(p,J); rad=[s for s in range(1<<p) if all(sum((s>>i&1) for i in range(p) if (i-j)%p in J)%2==0 for j in range(p))]
        # best invariant subgroup W avoiding z: greedy exhaustive closure
        els=[(e,s,0) for e in (0,1) for s in rad]; tt=(0,0,1); ti=(0,0,p-1)
        def clo(G):
            G=set(G)|{(0,0,0)}
            while True:
                N=G|{mul(mul(tt,x),ti) for x in G}; N|={mul(x,y) for x in N for y in N}
                if N==G: return frozenset(G)
                G=N
        seen={clo([])};st=list(seen);best=1
        while st:
            w=st.pop();best=max(best,len(w))
            for x in els:
                if x not in w:
                    c=clo(w|{x})
                    if (1,0,0) not in c and c not in seen: seen.add(c);st.append(c)
        G=p*2**(p+1); r=p-(len(rad).bit_length()-1)
        print(p,sorted(J),"|G|",G,"rank",r,"lower bound",p*2**(r+1),"best quotient of this form",G//best)
for p in range(2,9): table(p)
