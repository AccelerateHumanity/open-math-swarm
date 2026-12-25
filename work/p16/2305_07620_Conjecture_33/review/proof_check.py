# Independent recheck: uses only the lists AL, BL, FL parsed from solution.lean.
import re, os
from math import prod
from collections import Counter
s=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
A,B,F=(list(map(int,re.search(r'def %s : List \S+ := \[(.*?)\]'%n,s).group(1).split(','))) for n in('AL','BL','FL'))
print(len(A),len(B),A==sorted(A),B==sorted(B),min(A),min(B),Counter(A),Counter(B))
# 1. exact power-series division: prod(1-q^a)/prod(1-q^b), to order well past the degree
N=sum(A)+5
p=[1]+[0]*N
for a in A:
    for i in range(N,a-1,-1): p[i]-=p[i-a]
for b in B:
    for i in range(b,N+1): p[i]+=p[i-b]
d=sum(A)-sum(B)
print('degree',d,'len F',len(F),'series equals F, then zeros:',p==F+[0]*(N+1-len(F)))
# 2. direct product of [n]_q (as in the Lean theorem key)
def mul(x,y):
    r=[0]*(len(x)+len(y)-1)
    for i,c in enumerate(x):
        for j,e in enumerate(y): r[i+j]+=c*e
    return r
def Q(L):
    r=[1]
    for n in L: r=mul(r,[1]*n)
    return r
QA,QB=Q(A),Q(B)
print('F*prod[b]==prod[a]:',mul(F,QB)==QA,'degrees',len(QB)-1,len(QA)-1)
# 3. same identity at one large integer, which determines small-coefficient polynomials
q=1<<400
ev=lambda c: sum(x*q**i for i,x in enumerate(c))
g=lambda n:(q**n-1)//(q-1)
print('Kronecker:',ev(F)*prod(map(g,B))==prod(map(g,A)))
print('min coeff',min(F),'at',[i for i,c in enumerate(F) if c==min(F)],'palindromic',F==F[::-1],'f(1)',sum(F),sum(F)*prod(B)==prod(A))
# 4. cyclotomic exponents: #{a: n|a}-#{b: n|b}
print('cyclotomic exponents',{n:e for n in range(2,19) if (e:=sum(a%n==0 for a in A)-sum(b%n==0 for b in B))})
low=[sum(A[:l])-sum(B[:l]) for l in range(1,43)]
top=[sum(A[l-1:])-sum(B[l-1:]) for l in range(1,43)]
print('bottom slack',low); print('fails at l =',[i+1 for i,x in enumerate(low) if x<0],sum(A[:10]),sum(B[:10]))
print('top slack min',min(top),'at',top.index(min(top))+1)
