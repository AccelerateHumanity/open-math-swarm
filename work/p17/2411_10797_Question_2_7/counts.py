# char poly coefficients (trace t, second coefficient s) of the 60480 matrices of SL(3,4) and the order modulo scalars
from itertools import product
from collections import Counter
add=lambda a,b:a^b
def mul(a,b):
    r=0
    if b&1:r^=a
    if b&2:r^=a<<1
    return r^7 if r&4 else r
M=[[mul(a,b) for b in range(4)] for a in range(4)]
def mm(A,B): return tuple(M[A[3*i]][B[j]]^M[A[3*i+1]][B[3+j]]^M[A[3*i+2]][B[6+j]] for i in range(3) for j in range(3))
def sc(A): return A[0]==A[4]==A[8] and not(A[1]|A[2]|A[3]|A[5]|A[6]|A[7])
C=Counter()
for A in product(range(4),repeat=9):
    a,b,c,d,e,f,g,h,i=A
    if M[a][M[e][i]^M[f][h]]^M[b][M[d][i]^M[f][g]]^M[c][M[d][h]^M[e][g]]!=1: continue
    t=a^e^i; s=M[a][e]^M[b][d]^M[a][i]^M[c][g]^M[e][i]^M[f][h]
    k=1;B=A
    while not sc(B): B=mm(B,A);k+=1
    C[(t,s,k)]+=1
o=Counter()
for (t,s,k),v in sorted(C.items()): print(t,s,"order",k,v); o[k]+=v
print({k:v//3 for k,v in o.items()}, sum(o.values()))
# A8 by direct enumeration, and the domination check
from itertools import permutations
from math import gcd
a8=Counter()
for p in permutations(range(8)):
    seen=[0]*8;l=1;ev=0
    for x in range(8):
        n=0
        while not seen[x]: seen[x]=1;x=p[x];n+=1
        if n: l=l*n//gcd(l,n);ev+=n-1
    if ev%2==0:a8[l]+=1
psl={k:v//3 for k,v in o.items()}
print(sorted(a8.items()),sum(a8.values()))
A=sorted(a8.elements());P=sorted(Counter(psl).elements())
print("os(A8) dominates os(PSL(3,4)):",len(A)==len(P)==20160 and all(x>=y for x,y in zip(A,P)),"different:",A!=P)
