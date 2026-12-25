"""Independent recheck (reviewer PROOF): exact arithmetic with sympy, no import of the author's scripts."""
from sympy import *
from itertools import permutations, combinations
import random
x,a,b,t=symbols('x a b t')
def L(n,W):
    M=zeros(n)
    for (i,j),w in W.items():
        M[i,j]-=w;M[j,i]-=w;M[i,i]+=w;M[j,j]+=w
    return M
E=[(i,j) for i in (0,1) for j in (2,3,4)]
M=L(5,{e:(a if e[0]==0 else b) for e in E})
p=M.charpoly(x).as_expr()
print('charpoly',expand(p-x*(x-a-b)**2*(x**2-4*(a+b)*x+15*a*b))==0)
# automorphisms by brute force, edge orbit of (0,2)
S=set(map(frozenset,E))
A=[g for g in permutations(range(5)) if {frozenset(g[i] for i in e) for e in S}==S]
print('|Aut|',len(A),'orbit size',len({frozenset((g[0],g[2])) for g in A}))
# resistance by definition: r_ij = (e_i-e_j)^T L^+ (e_i-e_j), L^+=(L+J/n)^-1 - J/n
def R(M):
    n=M.shape[0];P=(M+ones(n)/n).inv()
    return sum(P[i,i]+P[j,j]-2*P[i,j] for i,j in combinations(range(n),2))
c=Rational(739,5865)
U=L(5,{e:1 for e in E});B=L(5,{e:(5*c if e[0]==0 else 12*c) for e in E})
for N,MM in(('unit',U),('broken',B)):
    ev=sorted((k,m) for k,m in MM.eigenvals().items())
    print(N,ev,'R pairwise',R(MM),'R spectral',5*sum(m/k for k,m in ev if k))
print('17c =',17*c,'> 2:',17*c>2)
# F values
F=lambda s:s[0]*sum(1/Rational(v) for v in s)
print('F unif',F([2,2,3,5]),'F broken',F([17,17,18,50]))
for m in range(3,8):
    s=symbols('s',positive=True)
    W={(i,j):(s if i==0 else 1) for i in(0,1) for j in range(2,m+2)}
    print('K2',m,expand(L(m+2,W).charpoly(x).as_expr()-x*(x-s-1)**(m-1)*(x**2-(m+1)*(s+1)*x+m*(m+2)*s))==0,end=' ')
print()
# Lemma of existence argument
Pp,AA,D,X,Y=symbols('P A D x y')
def bound(u): # vertices v,a,1,2,b ; averaged over 1<->2
    def q(u):
        r={(0,1):Pp,(0,2):Pp+X,(0,3):Pp+X,(0,4):Pp+AA,(1,2):X,(1,3):X,(1,4):AA,(2,3):D,(2,4):Y,(3,4):Y}
        return -sum(u[i]*u[j]*v for (i,j),v in r.items())
    # r(a,1),r(a,2) replaced by mean x: valid after averaging over swap
    v=list(u);v[2],v[3]=v[3],v[2]
    return (q(u)+q(v))/2/sum(k*k for k in u)
B1=bound((4,1,-4,0,-1));B2=bound((1,0,-1,3,-3))
print('bounds',B1,'|',B2)
tr=(4*Pp+2*AA+D+4*X+2*Y)/5
print('certificate',expand(Rational(17,37)*B1+Rational(20,37)*B2+(X-Y-AA)/148+3*(X+Y-AA-D)/148-Rational(45,148)*tr)==0, Rational(148,45)<Rational(10,3))
# numeric: lemma, trees, paths
import numpy as np
rng=np.random.default_rng(1)
def sp(n,ed,w):
    M=np.zeros((n,n))
    for (i,j),q in zip(ed,w):M[i,j]-=q;M[j,i]-=q;M[i,i]+=q;M[j,j]+=q
    return np.linalg.eigvalsh(M)[1:]
f=lambda e:e[0]*sum(1/e)
print('lemma max random',max(f(sp(5,[(0,1),(1,2),(1,3),(4,2),(4,3)],np.exp(rng.normal(0,1.5,5)))) for _ in range(60000)),148/45)
import networkx as nx
bad=0
for n in range(3,8):
  for T in nx.nonisomorphic_trees(n):
    ed=[tuple(e) for e in T.edges()];ix={frozenset(e):k for k,e in enumerate(ed)}
    au=[[ix[frozenset((g[u],g[v]))] for u,v in ed] for g in nx.isomorphism.GraphMatcher(T,T).isomorphisms_iter()]
    for _ in range(20):
        r=np.exp(rng.normal(0,1,n-1));rr=np.mean([r[q] for q in au],axis=0)
        e1,e2=sp(n,ed,1/r),sp(n,ed,1/rr)
        if e2[0]<e1[0]-1e-9 or abs(sum(1/e1)-sum(1/e2))>1e-8*sum(1/e1):bad+=1
print('tree averaging failures',bad)
for n in range(2,10):
    g=[np.sqrt(j*(n-j)) for j in range(n+1)];Sg=sum((g[j]-g[j-1])**2 for j in range(1,n+1))
    ed=[(j,j+1) for j in range(n-1)]
    opt=n*f(sp(n,ed,[g[j]/(2*g[j]-g[j-1]-g[j+1]) for j in range(1,n)]))
    mx=max(n*f(sp(n,ed,np.exp(rng.normal(0,1,n-1)))) for _ in range(2000))
    print('path',n,abs(opt-Sg)<1e-8,mx<=Sg+1e-9,end='; ')
print()
for W in(1,10,1e3,1e5):print('double star',W,f(sp(6,[(0,1),(0,2),(0,3),(1,4),(1,5)],[W,1,1,1,1])))
