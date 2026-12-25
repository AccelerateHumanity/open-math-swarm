"""Exact integer recheck of the counting part, with the transition table parsed from solution.lean, and
an automaton-free generation of the pairs (c,I) that recomputes state, successor and record change."""
import re,os,itertools
here=os.path.dirname(os.path.abspath(__file__))
src=open(os.path.join(here,'..','solution.lean')).read()
body=src[src.index('def next :'):src.index('/-- A labelled pair')]
S="s0 s1 vm vp d2 d1 d0 e2 e0".split(); ix={s:i for i,s in enumerate(S)}
T={}
for m in re.finditer(r'\| \.(\w+) => \[(.*?)\]',body,re.S):
    T[m[1]]=[(a,b=='true',g,int(d)) for a,b,g,d in re.findall(r'\(\.(\w+), (\w+), \.(\w), (-?\d+)\)',m[2])]
print({s:len(T[s]) for s in S})
# 1. state from the definition, all Boolean extensions
def fst(I,i):
    while i>0 and i-1 in I:i-=1
    return i
def state(c,I):
    k=len(c)-1;z=c[k];a=fst(I,k);q=fst(I,max(a-1,0));ca=c[a];cq=c[q];cy=c[max(k-1,0)]
    t=[]
    C={'s0':z==k and a==k,'s1':z==k and a<k,'vm':a<k and z<cy and z<ca,'vp':a<k and z<cy and ca<z,
       'd2':a==k and z<k and cq==k,'d1':a==k and z<cq<k,'d0':a==k and z<k and cq<=z,
       'e2':a<k and cy<z and ca<z<k and cq==k,'e0':a<k and cy<z and ca<z<k and cq<=z}
    t=[s for s in C if C[s]]; assert len(t)==1,(c,I,t); return t[0]
def GI(c,I):
    k=len(c)-1
    return all(c[i]<c[i+1] for i in I if i+1<k) and all(c[fst(I,max(fst(I,e)-1,0))]<=c[e] for e in range(k) if e not in I)
def rr(c,I): return sum(fst(I,u)==u and all(c[u]<x for x in c[u+1:]) for u in range(len(c)))
def is_bool(c):   # 321- and 3412-avoiding
    n=len(c)
    if any(c[i]>c[j]>c[k] for i,j,k in itertools.combinations(range(n),3)):return False
    return not any(c[k]<c[l]<c[i]<c[j] for i,j,k,l in itertools.combinations(range(n),4))
for n in range(1,8):  # completeness against all (c,I)
    direct=set()
    for c in itertools.permutations(range(n)):
        if is_bool(c):
            for bits in range(1<<(n-1)):
                I=frozenset(i for i in range(n-1) if bits>>i&1)
                if GI(c,I): direct.add((c,I))
    if n==1: L=[((0,),frozenset(),'s0',1)]
    else:
        N=[]
        for c,I,s,r in L:
            k=n-2
            for t,j,g,d in T[s]:
                cc={'I':c+(k+1,),'R':c[:-1]+(k+1,c[-1]),'L':tuple(k+1 if x==k else x for x in c)+(k,)}[g]
                N.append((cc,I|{k} if j else I,t,r+d))
        L=N
    assert len(L)==len(direct) and {(c,I) for c,I,_,_ in L}==direct
    assert all(state(c,I)==s and rr(c,I)==r for c,I,s,r in L)
    print('n',n,'pairs',len(L),'automaton = direct, labels and r correct')
# 2. matrices, certificate
M=[[0]*9 for _ in S];W=[[0]*9 for _ in S]
for s in S:
    for t,j,g,d in T[s]:M[ix[t]][ix[s]]+=1;W[ix[t]][ix[s]]+=d
mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
P=[[int(i==j) for j in range(9)] for i in range(9)]
for _ in range(11):P=mul(M,P)
K=[0,-22189,-39473,-32792,-16923,-26971,-8043,-26971,-21850]
F=[[(7499+K[t]-K[s])*M[t][s]-20000*W[t][s] for s in range(9)] for t in range(9)]
Q=mul(F,P);print('F',F);print('min of 81 coefficients',min(map(min,Q)))
print('M^11 row s0',P[0])
a=[1]+[0]*8;r=[1]+[0]*8;acc=[0,1,6,8]
for k in range(0,3001):
    if k<13 or k in(100,1000,3000):
        A=sum(a[i] for i in acc);B=sum(r[i] for i in acc)
        print('n',k+1,'Lev',A if k<13 else '..','rec',B if k<13 else '..','mean rec',B/A if k<200 else (B*10**12//A)/1e12)
        if k in(1000,): b0=(B*10**15//A)
        if k==3000: print('slope',((B*10**15//A)-b0)/2000/1e15)
    if k>=11: assert all(20000*r[i]<=(7499*k+400000+K[i])*a[i] for i in range(9))
    r=[sum(M[i][j]*r[j]+W[i][j]*a[j] for j in range(9)) for i in range(9)]
    a=[sum(M[i][j]*a[j] for j in range(9)) for i in range(9)]
print('potential inequality holds for 11<=k<=3000')
