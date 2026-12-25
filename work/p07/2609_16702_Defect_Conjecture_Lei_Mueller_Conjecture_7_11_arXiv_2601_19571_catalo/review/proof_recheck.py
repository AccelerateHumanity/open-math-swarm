# Independent recheck with own integer/rational linear algebra (Fractions only, no sympy)
from fractions import Fraction as F
A=[[0,0,0,1],[0,0,0,1],[1,1,0,1],[1,1,1,0]]
def layer(A,n,t):
    r=len(A); N=r*n
    M=[[0]*N for _ in range(N)]
    for v in range(r):
        for w in range(r):
            for g in range(n): M[v*n+g][w*n+(g+t)%n]+=A[v][w]
    return M
def rank(M):
    M=[[F(x) for x in r] for r in M]; rk=0
    for c in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(rk+1,len(M)):
            if M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[a-f*b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def mul(X,Y): 
    YT=list(zip(*Y)); return [[sum(a*b for a,b in zip(r,c)) for c in YT] for r in X]
def charpoly(M):  # Faddeev-LeVerrier, leading coeff first
    n=len(M); c=[F(1)]; B=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for k in range(1,n+1):
        AB=mul(M,B); ck=-sum(AB[i][i] for i in range(n))/F(k); c.append(ck)
        B=[[AB[i][j]+(ck if i==j else 0) for j in range(n)] for i in range(n)]
    return c
def mult1(c):
    m=0
    while True:
        q=[];s=F(0)
        for a in c: s=s+a; q.append(s)
        if q[-1]!=0: return m
        m+=1; c=q[:-1]
def ab(M):
    n=len(M); K=[[int(i==j)-M[i][j] for j in range(n)] for i in range(n)]
    return mult1(charpoly(M)), n-rank(K)
def sc(M):
    n=len(M)
    for T in (M,[list(r) for r in zip(*M)]):
        seen=set(); st=[0]
        while st:
            x=st.pop()
            for y in range(n):
                if T[x][y] and y not in seen: seen.add(y); st.append(y)
        if len(seen)<n: return False
    return True
print("charpoly A",[int(x) for x in charpoly(A)],"rank A+I",rank([[A[i][j]+(i==j) for j in range(4)] for i in range(4)]))
for t in (1,3):
    for m in range(5):
        M=layer(A,2**m,t); T=[list(r) for r in zip(*M)]
        print("p=2 tau",t,"m",m,"(a,b)",ab(M),"transpose",ab(T),"strong",sc(M))
M=layer(A,2,1); u=[1,1,-1,-1]; z=[-1,-1,3,0]
vec=lambda q:[s*q[v] for v in range(4) for s in (1,-1)]
ap=lambda M,x:[sum(a*b for a,b in zip(r,x)) for r in M]
x,y=vec(u),vec(z)
print("M x==x",ap(M,x)==x,"(M-I)y==x",[a-b for a,b in zip(ap(M,y),y)]==x)
B=[[0,0,1,1,0],[1,0,0,0,1],[0,1,0,1,0],[1,1,0,0,0],[1,0,0,1,0]]
print("5v charpoly",[int(c) for c in charpoly(B)])
for m in range(3):
    M=layer(B,3**m,1); print("p=3 5v m",m,ab(M),sc(M))
C=[[0,0,1],[1,0,1],[1,2,0]]
for m in range(4):
    M=layer(C,2**m,1); print("p=2 3v m",m,ab(M),sc(M))
