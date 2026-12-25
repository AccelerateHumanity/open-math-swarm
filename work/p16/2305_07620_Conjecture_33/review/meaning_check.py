"""Independent check of the counterexample from the lists in solution.lean; also small-case sanity of the statement."""
import re,ast,os
from math import gcd
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
A,B,F=[ast.literal_eval(re.search(r'def %s : List [ℕℤ] := (\[.*?\])'%n,src,re.S).group(1)) for n in('AL','BL','FL')]
def mulq(p,n):   # times [n]_q via running sums
    r=[];s=0
    for i in range(len(p)+n-1):
        if i<len(p): s+=p[i]
        if 0<=i-n<len(p): s-=p[i-n]
        r.append(s)
    return r
L=F;R=[1]
for b in B:L=mulq(L,b)
for a in A:R=mulq(R,a)
print("m",len(A),len(B),"sorted",A==sorted(A),B==sorted(B),"positive",min(A)>0,min(B)>0)
print("identity",L==R,"deg f",len(F)-1,"sumA-sumB",sum(A)-sum(B),"min coeff",min(F),"palindromic",F==F[::-1],"gcd",gcd(*F))
low=[sum(A[:l])-sum(B[:l]) for l in range(1,len(A)+1)]
top=[sum(A[l:])-sum(B[l:]) for l in range(len(A))]
print("bottom violations (1-based l,slack)",[(i+1,x) for i,x in enumerate(low) if x<0],"bottom l=1:",low[0],"l=m:",low[-1])
print("top violations",[(i+1,x) for i,x in enumerate(top) if x<0],"min top",min(top))
print("common entries of A and B:",sorted(set(A)&set(B)))
# removal of common entries does not matter here; padding by k ones on both sides:
from collections import Counter
e={d:sum(a%d==0 for a in A)-sum(b%d==0 for b in B) for d in range(2,19)}
print("cyclotomic exponents",{d:x for d,x in e.items() if x}, "f(1)=",sum(F))
# remark 32 sample
p=[1]
for a in(2,3,3,8,12):p=mulq(p,a)
g=[1,2,2,0,0,2,4,2,0,0,2,2,1]
for b in(1,1,4,4,6):g=mulq(g,b)
print("Remark 32 example identity",p==g)
