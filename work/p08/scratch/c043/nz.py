# Conj 4.17 and 4.9 of 2606.14241: minimal denominator / positivity of N^Z_lambda (t=q)
from sympy import *
import itertools
X,al,be,ga,de,q=symbols('xi alpha beta gamma delta q')
E=lambda i: al*be-ga*de*q**i
def P1(n): return (X*al+be)*(ga*de*(q**(3*n-1)-q**(2*n-1)-q**(2*n-2))+al*be*q**n)+(ga+X*de)*(-ga*de*q**(3*n-2)+al*be*(q**(2*n)+q**(2*n-1)-q**(n-1)))
def P2(n): return cancel((1-q**n)/(1-q))*E(n-1)*((1+X)*ga*de*q**(2*n-1)+(be*ga+X*al*de)*(q**n+q**(n-1))+(1+X)*al*be)
def b(n): return factor(cancel(together((P1(n)+P2(n))/(E(2*n-2)*E(2*n)))))
def Q1(n): return cancel((1-q**(n-1))/(1-q))*(al+ga*q**(n-1))*(be+de*q**(n-1))*E(n-1)
def Q2(n): return q**(n-1)*((al+be)*(ga*de*q**(2*n-2)-2*ga*de*q**(n-1)+al*be)-(ga+de)*(ga*de*q**(2*n-2)-2*al*be*q**(n-1)+al*be)-(1-q)*(al+de*q**(n-1))*(be+ga*q**(n-1)))
def l(n): return factor(cancel(together(cancel((1-q**n)/(1-q))*E(n-2)*(X*al+ga*q**(n-1))*(be+X*de*q**(n-1))*(Q1(n)+Q2(n))/(E(2*n-2)**2*E(2*n-3)*E(2*n-1)))))
M=4
nu=[{0:Integer(1)}]
for n in range(M):
    d={}
    for k in range(n+2):
        v=nu[n].get(k-1,0)-b(n)*nu[n].get(k,0)-(l(n)*nu[n-1].get(k,0) if n else 0)
        d[k]=factor(cancel(together(v)))
    nu.append(d)
def conj(lam): return [sum(1 for x in lam if x>j) for j in range(lam[0])] if lam and lam[0] else []
for n,lams in ((1,[(1,),(2,),(3,),(4,)]),(2,[(1,0),(1,1),(2,0),(2,1),(2,2),(3,0)]),(3,[(1,0,0),(1,1,0),(1,1,1),(2,1,1)])):
  for lam in lams:
    mat=Matrix(n,n,lambda i,j: nu[lam[i]+n-1-i].get(n-1-j,0))
    N=factor(cancel(together(mat.det(method='berkowitz')))); num,den=fraction(N)
    c=conj(lam); D=1
    for i in range(1,n+1):
        for j in range(1,lam[i-1]+1): D*=E(lam[i-1]-c[j-1]+2*n-2-i+j)
    r=cancel(den/D); g=Poly(expand(cancel(N*D)*(-1)**sum(lam)),X,al,be,ga,de,q)
    print(n,lam,"den ratio",r,"positive",all(t>0 for t in g.coeffs()),flush=True)
