# Independent brute-force check (exact Z[phi] arithmetic, matrices, no recursion): H3, F4(sampled), B3.
# J(w) from its definition, pbr from its definition (all prefixes), compared with I(w).
import sys, random
from collections import deque
class Z:
    __slots__=('a','b')
    def __init__(s,a,b=0): s.a=a;s.b=b
    def __add__(s,o): return Z(s.a+o.a,s.b+o.b)
    def __mul__(s,o): return Z(s.a*o.a+s.b*o.b,s.a*o.b+s.b*o.a+s.b*o.b)
    def k(s): return(s.a,s.b)
def sign(k):
    p=2*k[0]+k[1];q=k[1]
    if p==q==0:return 0
    if p>=0 and q>=0:return 1
    if p<=0 and q<=0:return -1
    return (1 if p*p>5*q*q else -1)*(1 if p>0 else -1)
def run(T,n,sample=None):
    A=[[2*(i==j) and Z(2) or Z(0) for j in range(n)]for i in range(n)]
    A=[[Z(2) if i==j else Z(0) for j in range(n)]for i in range(n)]
    for i in range(n-1):A[i][i+1]=Z(-1);A[i+1][i]=Z(-1)
    if T=='H':A[0][1]=A[1][0]=Z(0,-1)
    if T=='B':A[n-1][n-2]=Z(-2)
    if T=='F':A[2][1]=Z(-2)
    def s(i,x):
        t=Z(0)
        for j in range(n):t=t+A[i][j]*Z(*x[j])
        return tuple((x[j][0]-t.a,x[j][1]-t.b) if j==i else x[j] for j in range(n))
    e=[tuple((int(i==j),0) for j in range(n)) for i in range(n)]
    roots=set(e);Q=deque(e)
    while Q:
        x=Q.popleft()
        for i in range(n):
            y=s(i,x)
            if y not in roots:roots.add(y);Q.append(y)
    pos=lambda x:all(sign(c)>=0 for c in x)
    P=[x for x in roots if pos(x)]; idx={}
    for i,x in enumerate(P):idx[x]=i+1;idx[tuple((-a,-b) for a,b in x)]=-(i+1)
    N=len(P);S=[tuple(idx[s(i,x)] for x in P) for i in range(n)]
    ap=lambda p,k:p[k-1] if k>0 else -p[-k-1]
    mul=lambda p,q:tuple(ap(p,k) for k in q)
    E=tuple(range(1,N+1));W={E};Q=deque([E])
    refl={}
    while Q:
        w=Q.popleft()
        for i in range(n):
            x=mul(w,S[i])
            if x not in W:W.add(x);Q.append(x)
            # reflection w s_i w^-1 of root w(alpha_i)
            r=abs(w[idx[e[i]]-1])
            if r not in refl:
                inv=[0]*N
                for a,b in enumerate(w):inv[abs(b)-1]=(a+1)*(1 if b>0 else -1)
                refl[r]=mul(x,tuple(inv))
    I={w:frozenset(-b for b in w if b<0) for w in W}; ln=lambda w:len(I[w])
    L=list(W)
    if sample:random.seed(2);L=random.sample(L,sample)
    bad=0;tot=0
    for w in L:
        below=[h for h in W if I[h]<=I[w]];J=[]
        for a in I[w]:
            H=[h for h in below if a not in I[h]];m=max(H,key=ln)
            if all(I[h]<=I[m] for h in H):J.append(a)
        for b in I[w]:
            tot+=1;tb=refl[b];found=False;seen={E};Q=[E]
            while Q and not found:
                u=Q.pop()
                for a in J:
                    v=mul(u,refl[a])
                    if ln(v)<=ln(u):continue
                    # palindrome u t_a u^-1 = t_b ? second half prefixes are t_b * (prefix); test via lengths
                    if ln(mul(tb,v))>=ln(mul(tb,u)):continue
                    if v==mul(tb,u):found=True;break
                    if v not in seen:seen.add(v);Q.append(v)
            bad+=not found
    print(T,n,'|W|',len(W),'w tested',len(L),'pairs',tot,'failures',bad)
run('B',3);run('H',3);run('F',4,40)
